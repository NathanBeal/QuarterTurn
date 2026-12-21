#!/usr/bin/env python3
"""Rebuild the café lists Quarter Turn shows on its Journal map.

    cafes/update.py                    # read the guides, rewrite lists.json
    cafes/update.py --check            # say what would change, write nothing
    cafes/update.py --accept nyc       # let a big change through for a city
    cafes/update.py --accept all

Every city has a handful of published guides (guides.json). A café's place on
the list is how many of them name it; between two named as often, the one in
the newer guides goes first. Only names are taken from a guide, and each
list carries the guides it came from, with links, so the app can credit them.

Three things keep a bad day from reaching the app:
  - A guide that cannot be read, or suddenly names far fewer cafés than it
    did, is taken from seen.json, the last good reading of it.
  - Guides older than three years do not count.
  - A city whose list would change by more than a third is left as it was and
    the run fails, which is what sends the email. Look, then run --accept.
    It fails too when most of the guides cannot be read.

Around the World is one more list, made the same way from guides to the whole
world. Names repeat between countries, so there a café is its name and its
country. A town with no coordinates in guides.json ("towns") is listed but gets
no pin, and is mentioned at the end of the run.

No dependencies; runs on the 1st of each month from .github/workflows/cafes.yml.
"""

import argparse
import datetime
import html
import itertools
import json
import pathlib
import re
import sys
import unicodedata
import urllib.parse
import urllib.request
import urllib.robotparser

HERE = pathlib.Path(__file__).resolve().parent
AGENT = "Mozilla/5.0 (compatible; cafe-list-reader/1.0)"
LONGEST = 25            # cafés on a list
LONGEST_WORLD = 100     # and on the one for everywhere
LEAST_VOTES = 2         # guides that have to name one
LEAST_GUIDES = 3        # readable guides a city needs
OLDEST = datetime.timedelta(days=3 * 365)
BIG_CHANGE = 1 / 3

unread = []             # guides this run could not read

# How each site marks a café: the heading's tag, something its HTML has to
# contain, and the part of its text that is the name.
RULES = {
    "timeout.com": dict(tag="h3", text=r"^\d+\.\s*(.+)"),
    "theinfatuation.com": dict(tag="h2", has="venue-title"),
    "roadbook.com": dict(tag="h3"),
    "lonelyplanet.com": dict(tag="h3", text=r"^\d+\.\s*(.+)"),
    "insidehook.com": dict(tag="h2"),
    "thedailymeal.com": dict(tag="h2"),
    "tastingtable.com": dict(tag="h2", skip=r"^(Methodology|Recommended)$"),
    "wheatlesswanderlust.com": dict(tag="h3", has="wp-block-heading", skip=r"^Honorable"),
    "sprudge.com": dict(tag="h2", has=r"<h2>"),
    "littlechicagoguide.com": dict(tag="h3", text=r"^\d+\.\s*(.+)"),
    "pdxmonthly.com": dict(tag="h3", has=r"<h3>\s*<a "),
    "seattlemet.com": dict(tag="h[23]", has=r"<h[23]>\s*<a "),
    "travelportland.com": dict(tag="h4", has="wp-block-heading"),
    "portland.citycast.fm": dict(tag="h2", skip=r"^More about"),
    "newsweek.com": dict(tag="h3", text=r"^\d+\.\s*(.+?)\s+\d"),
    "olivemagazine.com": dict(tag="h3", text=r"^(.+?),"),
}

# The guides to the whole world: what holds a café, and - in its text - the
# name and where it says it is.
WORLD_RULES = {
    "worthajourney.com": (r'<div class="head">\s*<h2>.*?</h2>\s*<p class="place">.*?</p>', None),
    "luxurycolumnist.com": (r"<h3\b.*?</h3>", r"^\d+\.\s*(.+?),\s*(.+)$"),
    "cornercoffeestore.com": (r"<h3\b.*?</h3>", r"^\d+\.\s*(.+?)\s+[-–—]\s+(.+)$"),
}

# How the guides write a country, and its ISO code. Half of the United Kingdom
# goes by its own name, and America by its states.
COUNTRIES = {
    "AE": "UAE|United Arab Emirates", "AL": "Albania", "AM": "Armenia", "AR": "Argentina", "AT": "Austria",
    "AU": "Australia", "AZ": "Azerbaijan", "BE": "Belgium", "BG": "Bulgaria", "BO": "Bolivia", "BR": "Brazil",
    "BY": "Belarus", "CA": "Canada", "CH": "Switzerland", "CL": "Chile", "CN": "China", "CO": "Colombia",
    "CR": "Costa Rica", "CY": "Cyprus", "CZ": "Czech Republic|Czechia", "DE": "Germany", "DK": "Denmark",
    "DO": "Dominican Republic", "EC": "Ecuador", "EE": "Estonia", "EG": "Egypt", "ES": "Spain", "ET": "Ethiopia",
    "FI": "Finland", "FR": "France", "GB": "United Kingdom|UK|U.K.|England|Scotland|Wales|Northern Ireland",
    "GE": "Georgia", "GR": "Greece", "GT": "Guatemala", "HK": "Hong Kong", "HN": "Honduras", "HR": "Croatia",
    "HU": "Hungary", "ID": "Indonesia", "IE": "Ireland", "IN": "India", "IS": "Iceland", "IT": "Italy",
    "JM": "Jamaica", "JP": "Japan", "KR": "South Korea|Republic of Korea|Korea", "LK": "Sri Lanka",
    "LT": "Lithuania", "LU": "Luxembourg", "LV": "Latvia", "ME": "Montenegro", "MK": "Macedonia|North Macedonia",
    "MX": "Mexico|México", "MY": "Malaysia", "NI": "Nicaragua", "NL": "Netherlands|The Netherlands",
    "NO": "Norway", "NZ": "New Zealand", "OM": "Oman", "PE": "Peru", "PH": "The Philippines|Philippines",
    "PL": "Poland", "PR": "Puerto Rico", "PT": "Portugal", "PY": "Paraguay", "QA": "Qatar", "RO": "Romania",
    "RS": "Serbia", "RW": "Rwanda", "SA": "Saudi Arabia", "SE": "Sweden", "SG": "Singapore", "SI": "Slovenia",
    "SK": "Slovakia", "SV": "El Salvador", "TH": "Thailand", "TN": "Tunisia", "TR": "Turkey|Türkiye",
    "TW": "Taiwan", "UA": "Ukraine", "UY": "Uruguay", "VE": "Venezuela", "VN": "Vietnam", "ZA": "South Africa",
    "US": "USA|United States|California|New York|Washington",
}
CODES = {name.lower(): code for code, names in COUNTRIES.items() for name in names.split("|")}

# Words that come and go between one guide's spelling of a name and the next.
LOOSE = set("the and coffee coffees cafe caffe roaster roasters roastery roasting co company shop bar "
            "house espresso bakery kitchen stand academy specialty lifestyle".split())


def words(text):
    text = re.sub(r"['’‘]", "", text)
    text = unicodedata.normalize("NFKD", text)
    text = "".join(c for c in text if not unicodedata.combining(c)).lower()
    return re.findall(r"[a-z0-9]+", text)


def clean(name):
    """A name as the guide gives it, less the street or branch after it."""
    name = re.sub(r"\s+", " ", name).strip()
    name = re.split(r"\s*\(|,\s|\s+[-–—]\s+|\s+@\s*", name)[0]
    return name.strip(" .:")


def key(name, aliases):
    kept = [w for w in words(name) if w not in LOOSE]
    found = " ".join(kept or words(name))
    return aliases.get(found, found)


def fetch(url):
    parts = urllib.parse.urlsplit(url)
    robots = urllib.robotparser.RobotFileParser()
    root = f"{parts.scheme}://{parts.netloc}"
    robots.parse(get(root + "/robots.txt").splitlines())
    if not robots.can_fetch(AGENT, url):
        raise ValueError("robots.txt says no")
    return get(url)


def get(url):
    request = urllib.request.Request(url, headers={"User-Agent": AGENT})
    with urllib.request.urlopen(request, timeout=30) as reply:
        return reply.read().decode("utf-8", "ignore")


def text_of(markup):
    return re.sub(r"\s+", " ", html.unescape(re.sub(r"<[^>]+>", " ", markup))).strip()


def without_code(page):
    return re.sub(r"<(script|style)\b.*?</\1>", " ", page, flags=re.S)


def names_in(page, url):
    site = urllib.parse.urlsplit(url).netloc.removeprefix("www.")
    rule = RULES[site]
    names = []
    for match in re.finditer(rf"<({rule['tag']})\b[^>]*>.*?</\1>", without_code(page), re.S):
        if "has" in rule and not re.search(rule["has"], match.group()):
            continue
        text = text_of(match.group())
        if "skip" in rule and re.search(rule["skip"], text):
            continue
        if "text" in rule:
            found = re.search(rule["text"], text)
            if not found:
                continue
            text = found.group(1)
        text = clean(text)
        if text and len(text) <= 45 and text not in names:
            names.append(text)
    return names


def date_of(page, guide):
    if "date" in guide:
        return guide["date"]
    for field in [guide.get("dated"), "dateModified", "datePublished", "article:modified_time"]:
        if not field:
            continue
        found = re.search(re.escape(field) + r'"\s*(?::|content=)\s*"(\d{4}-\d\d-\d\d)', page)
        if found:
            return found.group(1)
    raise ValueError("no date on the page")


def read_guide(guide, seen, notes):
    """This guide's date and names, or the last good reading of them."""
    before = seen.get(guide["url"])
    try:
        page = fetch(guide["url"])
        names, date = names_in(page, guide["url"]), date_of(page, guide)
        if len(names) < 4 or (before and len(names) < len(before["names"]) / 2):
            raise ValueError(f"only {len(names)} cafés found on the page")
        seen[guide["url"]] = {"date": date, "names": names}
    except Exception as problem:  # a site down or redesigned: any of many errors
        unread.append(guide["url"])
        notes.append(f"{guide['name']} ({guide['url']}): {problem}"
                     + (" - using the last good reading" if before else " - left out"))
    return seen.get(guide["url"])


def world_names(config, seen, notes):
    """The World's 100 regional lists: (country, name), in order."""
    found = {}
    for country, url in config["pages"].items():
        try:
            page = fetch(url)
            text = html.unescape(re.sub(r"<[^>]+>", "\n", without_code(page)))
            lines = [line.strip() for line in text.split("\n") if line.strip()]
            names = [lines[i + 1] for i, line in enumerate(lines[:-2])
                     if re.fullmatch(r"\d{1,3}", line) and lines[i + 2] == country]
            if len(names) < 3:
                raise ValueError(f"only {len(names)} cafés found")
            seen[url] = {"date": date_of(page, {}), "names": names}
        except Exception as problem:
            notes.append(f"{config['name']} ({url}): {problem}")
        if url in seen:
            found[country] = (url, seen[url])
    return found


def placed(place):
    """"San Diego, CA, United States" as ("San Diego", "US"). A guide that
    gives only the state or the country gives no town."""
    parts = [part.strip() for part in place.split(",")]
    american = re.search(r"\(USA\)$", parts[-1])
    code = "US" if american else CODES.get(parts[-1].lower())
    town = parts[0] if len(parts) > 1 and parts[0].lower() not in CODES or parts[0] in ("Singapore", "Hong Kong") else None
    if code == "US" and town:
        town = re.sub(r"\s+[A-Z]{2}$", "", town)
    return town, code


def world_cafes(guide):
    """What a guide to the whole world names: [name, town, country code]."""
    cafes, dates = [], []
    for url in guide.get("pages", [guide["url"]]):
        page = fetch(url)
        dates.append(date_of(page, guide))
        if "pages" in guide:
            # The World's 100: the number, the name and the country, a line each.
            lines = [line.strip() for line in html.unescape(re.sub(r"<[^>]+>", "\n", without_code(page))).split("\n")]
            lines = [line for line in lines if line]
            found = [(lines[i + 1], lines[i + 2]) for i, line in enumerate(lines[:-2]) if re.fullmatch(r"\d{1,3}", line)]
        else:
            site = urllib.parse.urlsplit(url).netloc.removeprefix("www.")
            block, line = WORLD_RULES[site]
            found = []
            for markup in re.findall(block, without_code(page), re.S):
                if line:
                    said = re.search(line, text_of(markup))
                    found += [said.groups()] if said else []
                else:
                    found.append(tuple(text_of(part) for part in re.split(r"</h2>", markup)))
        for name, place in found:
            town, code = placed(place)
            if code:
                cafes.append([clean(name), town, code])
    return cafes, max(dates)


def build_world(config, seen, today, notes):
    """The list for everywhere, from the guides to everywhere."""
    sources, votes, towns, fresh = [], {}, {}, {}
    for guide in config["guides"]:
        slot = guide["url"] + "#world"
        before = seen.get(slot)
        try:
            cafes, date = world_cafes(guide)
            if len(cafes) < 4 or (before and len(cafes) < before["count"] / 2):
                raise ValueError(f"only {len(cafes)} cafés found on the page")
            fresh[slot] = {"date": date, "count": len(cafes), "cafes": cafes}
        except Exception as problem:
            unread.append(guide["url"])
            notes.append(f"{guide['name']} ({guide['url']}): {problem}"
                         + (" - using the last good reading" if before else " - left out"))
        reading = fresh.get(slot) or before
        if not reading:
            continue
        if today - datetime.date.fromisoformat(reading["date"]) > OLDEST:
            notes.append(f"{guide['name']} ({guide['url']}): from {reading['date']}, too old to count")
            continue
        index = len(sources)
        sources.append({"name": guide["name"], "url": guide["url"], "date": reading["date"]})
        for name, town, code in reading["cafes"]:
            place = (key(name, config["aliases"]), code)
            votes.setdefault(place, {}).setdefault(index, name)
            if town:
                towns.setdefault(place, town)

    # Kept for a bad day: only the cafés another guide names too, by name. The
    # whole of a guide, in its own order, is the guide's to publish.
    for slot, reading in fresh.items():
        agreed = [cafe for cafe in reading["cafes"] if len(votes[key(cafe[0], config["aliases"]), cafe[2]]) >= LEAST_VOTES]
        seen[slot] = reading | {"cafes": sorted(agreed, key=lambda cafe: cafe[0].lower())}

    if len(sources) < LEAST_GUIDES:
        notes.append(f"{config['name']}: only {len(sources)} guides to go on - list left as it was")
        return None, votes

    cafes = []
    for (name_key, code), named in ranked(votes, sources)[:LONGEST_WORLD]:
        where = f"{code}|{name_key}"
        town = config["homes"].get(where) or towns.get((name_key, code))
        cafe = {"name": spelled(named, sources), "match": name_key, "guides": sorted(named), "region": code}
        if town:
            cafe["town"] = town
        spot = config["towns"].get(f"{code}|{town}")
        if spot:
            cafe["latitude"], cafe["longitude"] = spot
        else:
            notes.append(f"{config['name']}: no coordinates for {cafe['name']} ({code}|{town}), so no pin")
        cafes.append(cafe)
    return {k: config[k] for k in ("id", "name", "country", "latitude", "longitude", "radius")} \
        | {"guides": sources, "cafes": cafes}, votes


def ranked(votes, sources):
    """Most guides first, then the newer guides, and only what enough name."""
    def order(item):
        name_key, named = item
        newest = sum(datetime.date.fromisoformat(sources[i]["date"]).toordinal() for i in named)
        return (-len(named), -newest, name_key)

    return [item for item in sorted(votes.items(), key=order) if len(item[1]) >= LEAST_VOTES]


def build(config, seen, today, notes):
    aliases = config["aliases"]
    votes = {}   # city -> key -> [(guide index, name)]
    guides = {}  # city -> [guide]
    for city in config["cities"]:
        guides[city["id"]], votes[city["id"]] = [], {}
        for guide in city["guides"]:
            reading = read_guide(guide, seen, notes)
            if not reading:
                continue
            if today - datetime.date.fromisoformat(reading["date"]) > OLDEST:
                notes.append(f"{guide['name']} ({guide['url']}): from {reading['date']}, too old to count")
                continue
            index = len(guides[city["id"]])
            guides[city["id"]].append({"name": guide["name"], "url": guide["url"], "date": reading["date"]})
            for name in reading["names"]:
                named = votes[city["id"]].setdefault(key(name, aliases), {})
                named.setdefault(index, name)

    # The World's 100 gives a country, not a city, so it counts only for a
    # café one of these cities' guides already names, and only one city's.
    world = world_names(config["world"], seen, notes)
    for country, (url, reading) in world.items():
        here = [c["id"] for c in config["cities"] if c["country"] == country]
        added = {}
        for name in reading["names"]:
            name_key = key(name, aliases)
            homes = [c for c in here if name_key in votes[c]]
            sure = config["world"]["confirmed"].get(name_key)
            if sure in here:
                homes = [sure]
            if len(homes) != 1:
                continue
            city = homes[0]
            if city not in added:
                added[city] = len(guides[city])
                guides[city].append({"name": config["world"]["name"], "url": url, "date": reading["date"]})
            votes[city].setdefault(name_key, {}).setdefault(added[city], name)

    lists = []
    for city in config["cities"]:
        sources = guides[city["id"]]
        if len(sources) < LEAST_GUIDES:
            notes.append(f"{city['name']}: only {len(sources)} guides to go on - list left as it was")
            continue

        cafes = [{"name": spelled(named, sources), "match": name_key, "guides": sorted(named)}
                 for name_key, named in ranked(votes[city["id"]], sources)[:LONGEST]]
        lists.append({k: city[k] for k in ("id", "name", "country", "latitude", "longitude", "radius")}
                     | {"guides": sources, "cafes": cafes})

    worldwide, votes["world"] = build_world(config["worldwide"], seen, today, notes)
    return lists + ([worldwide] if worldwide else []), votes


def spelled(named, sources):
    """The commonest spelling, and of those the newest guide's."""
    names = list(named.values())
    return max(named.items(), key=lambda item: (names.count(item[1]), sources[item[0]]["date"]))[1]


def change(old, new):
    before = {c["match"] + c.get("region", "") for c in old["cafes"]}
    after = {c["match"] + c.get("region", "") for c in new["cafes"]}
    return sorted(after - before), sorted(before - after), len(before ^ after) / max(1, len(before | after))


def main():
    options = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    options.add_argument("--check", action="store_true", help="write nothing")
    options.add_argument("--accept", action="append", default=[], help="a city id, or all")
    options.add_argument("--near", action="store_true", help="names that may be one café spelled two ways")
    args = options.parse_args()

    config = json.loads((HERE / "guides.json").read_text())
    seen_file, lists_file = HERE / "seen.json", HERE / "lists.json"
    seen = json.loads(seen_file.read_text()) if seen_file.exists() else {}
    old = json.loads(lists_file.read_text()) if lists_file.exists() else {"version": 1, "cities": []}
    before = {c["id"]: c for c in old["cities"] + [old[k] for k in ["world"] if k in old]}
    today = datetime.date.today()

    notes, held, final = [], [], []
    built, votes = build(config, seen, today, notes)
    built = {c["id"]: c for c in built}
    for city in config["cities"] + [config["worldwide"]]:
        was, now = before.get(city["id"]), built.get(city["id"])
        if was and now:
            added, gone, share = change(was, now)
            if added or gone:
                print(f"{city['name']}: +{', '.join(added) or 'none'}  -{', '.join(gone) or 'none'}")
            if share > BIG_CHANGE and not {"all", city["id"]} & set(args.accept):
                held.append(city)
                now = was
        chosen = now or was
        if chosen:
            chosen = {k: v for k, v in chosen.items() if k != "updated"}
            same = was and {k: v for k, v in was.items() if k != "updated"} == chosen
            chosen["updated"] = was["updated"] if same else today.isoformat()
            final.append(chosen)

    for city in final:
        print(f"\n{city['name']}: {len(city['cafes'])} cafés from {len(city['guides'])} guides")
        for rank, cafe in enumerate(city["cafes"], 1):
            print(f"  {rank:2} {cafe['name']:<34} {len(cafe['guides'])}  "
                  + ", ".join(city["guides"][i]["name"] for i in cafe["guides"]))
    if args.near:
        for city, named in votes.items():
            named = [" ".join(reversed(n)) if isinstance(n, tuple) else n for n in named]
            for a, b in itertools.combinations(sorted(named), 2):
                if set(a.split()) < set(b.split()) or set(b.split()) < set(a.split()) or a.replace(" ", "") == b.replace(" ", ""):
                    print("near:", city, "|", a, "|", b)

    if not args.check:
        # Beside the cities rather than among them: versions before the world
        # list look only at the cities, and would offer it as one.
        cities = [c for c in final if c["id"] != "world"]
        world = {"world": c for c in final if c["id"] == "world"}
        lists_file.write_text(json.dumps({"version": 1, "checked": today.isoformat(), "cities": cities} | world, indent=1, ensure_ascii=False) + "\n")
        seen_file.write_text(json.dumps(seen, indent=1, ensure_ascii=False, sort_keys=True) + "\n")

    if notes:
        print("\nWorth a look:")
        for note in notes:
            print("  " + note)
    total = sum(len(c["guides"]) for c in config["cities"] + [config["worldwide"]])
    if len(unread) > total / 2:
        print(f"\n{len(unread)} of {total} guides could not be read, so nothing new is getting in.")
        if not held:
            sys.exit(1)
    if held:
        ids = " ".join("--accept " + c["id"] for c in held)
        sys.exit("\nBig change held back in " + ", ".join(c["name"] for c in held) + f". If it looks right: cafes/update.py {ids}")


if __name__ == "__main__":
    main()
