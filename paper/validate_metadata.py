"""Validate the Cube4 Zenodo deposit against the article before release."""
import json
from pathlib import Path
import re

PAPER = Path(__file__).resolve().parent
SOURCE = "10.48550/arxiv.2603.25643"
ORCID = "0009-0005-9120-0802"


def require(condition, message):
    if not condition:
        raise SystemExit(f"FAIL: Zenodo metadata: {message}")


def doi(identifier):
    return re.sub(r"^(?:https?://(?:dx\.)?doi\.org/|doi:\s*)", "",
                  identifier.strip().casefold()).rstrip("/")


def main():
    raw = (PAPER.parent / ".zenodo.json").read_bytes()
    require(raw == (PAPER / "ZENODO_METADATA.json").read_bytes(),
            "the two metadata files differ")
    record = json.loads(raw)
    refs = [r for r in record.get("related_identifiers", [])
            if doi(r["identifier"]) == SOURCE]
    require(len(refs) == 1 and refs[0]["relation"] == "cites"
            and refs[0]["resource_type"] == "publication-preprint",
            f"expected exactly one outgoing cites relationship to {SOURCE}")

    tex = (PAPER / "paper.tex").read_text(encoding="utf-8")
    title = re.search(r"\\title(?:\[[^]]*\])?\{([^{}]+)\}", tex)
    require(title and title[1] == record["title"], "article title mismatch")
    version = record["version"]
    require(re.fullmatch(r"\d+\.\d+\.\d+", version)
            and rf"\date{{Version {version}}}" in tex, "article version mismatch")
    require(record["upload_type"] == "publication"
            and record["publication_type"] == "preprint", "expected a preprint")
    require(record["creators"] == [{"name": "Edgeley, David S.", "orcid": ORCID,
                                   "affiliation": "Independent Researcher"}]
            and r"\author{David S. Edgeley}" in tex and ORCID in tex,
            "author, affiliation or ORCID mismatch")
    require(record["description"].strip() and record["keywords"],
            "missing abstract or keywords")
    require(record["license"] == "CC-BY-4.0" and "MIT" in record["notes"],
            "expected CC BY 4.0 for text and MIT for code")
    heading = "Author contributions and AI declaration"
    statement = tex.partition(r"\section*{" + heading + "}")[2].strip().split("\n\n")[0]
    require("generative AI tools" in statement and heading in record["notes"]
            and " ".join(statement.split()) in " ".join(record["notes"].split()),
            "missing or inconsistent AI declaration")
    print(f"[PASS] Zenodo preprint {version} cites {SOURCE}")


if __name__ == "__main__":
    main()
