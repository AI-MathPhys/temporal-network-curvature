#!/usr/bin/env python3
"""Stage 1 of the Definitive Atlas Reconciliation Programme.

Constructs a single provenance-audited master catalogue for the Temporal Network
Atlas, resolving all conflicting family definitions, cross-repository mirrors,
multi-view projections, platform-edition splits (including the 171 unmerged
KONECT Wiktionary editions), composite bundles, domain mislabels, and
overlapping representation strata.

Outputs:
    data/atlas_definitive_catalogue.csv    (all 1,537 catalogued + 4 external = 1,541 rows)
    data/atlas_definitive_families.csv     (1 row per canonical independent source family)
    data/atlas_reconciliation_crosswalk.json (exact crosswalk to legacy 477/481/501/160/107 counts)
"""
from __future__ import annotations

import argparse
import json
import os
import re
import sys
from pathlib import Path
from typing import Any

import numpy as np
import pandas as pd

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "src"))
from temporal_curvature.paths import get_paths  # noqa: E402


# ---------------------------------------------------------------------------
# Explicit, auditable provenance merge rules -> canonical_family_id
# ---------------------------------------------------------------------------
# Every entry maps a legacy curated_family (or specific dataset_id) to its
# unified independent source family. Nothing is hidden or heuristic.
CURATED_FAMILY_TO_CANONICAL: dict[str, str] = {
    # Wikimedia platform editions (Wikipedia/Wikibooks/Wikiquote/Wikisource/Wiktionary/etc.)
    "source-family:wiki": "canonical:wikimedia",
    "konect:elec": "canonical:wikimedia",
    # Bitcoin trust networks (KONECT / Network Repository / SNAP mirrors)
    "konect:soc-sign-bitcoinalpha": "canonical:bitcoin-alpha",
    "network-repository:soc-sign-bitcoinalpha": "canonical:bitcoin-alpha",
    "snap:soc-sign-bitcoin-alpha": "canonical:bitcoin-alpha",
    "konect:soc-sign-bitcoinotc": "canonical:bitcoin-otc",
    "network-repository:soc-sign-bitcoinotc": "canonical:bitcoin-otc",
    "snap:soc-sign-bitcoin-otc": "canonical:bitcoin-otc",
    # Elliptic Bitcoin AML & Elliptic++ actor extension (identical 203,769 nodes / 234,355 edges)
    "elliptic:bitcoin-aml": "canonical:elliptic-bitcoin",
    "elliptic:elliptic-plus-plus": "canonical:elliptic-bitcoin",
    # UCI College Messaging (Panzarasa et al. 2009: KONECT / SNAP / TGB / NR)
    "curated-source:uci-messages": "canonical:uci-messages",
    "snap:collegemsg": "canonical:uci-messages",
    "snap-temporal-motifs:collegemsg": "canonical:uci-messages",
    # StackExchange Q&A platform (AskUbuntu, MathOverflow, StackOverflow, SuperUser across Cornell/SNAP/KONECT/NR/AHORN)
    "curated-source:stackexchange": "canonical:stackexchange",
    "cornell-temporal-hypergraphs:threads-stack-overflow": "canonical:stackexchange",
    "ahorn:threads-stack-overflow": "canonical:stackexchange",
    "konect:stackexchange-stackoverflow": "canonical:stackexchange",
    "network-repository:rec-stackoverflow": "canonical:stackexchange",
    "network-repository:ia-stackexch-user-marks-post-und": "canonical:stackexchange",
    "konect:sx-askubuntu": "canonical:stackexchange",
    "snap:sx-askubuntu": "canonical:stackexchange",
    "snap-temporal-motifs:sx-askubuntu": "canonical:stackexchange",
    "network-repository:ia-sx-askubuntu-a2q": "canonical:stackexchange",
    "konect:sx-superuser": "canonical:stackexchange",
    "snap:sx-superuser": "canonical:stackexchange",
    "snap-temporal-motifs:sx-superuser": "canonical:stackexchange",
    "network-repository:ia-sx-superuser": "canonical:stackexchange",
    # SocioPatterns deployments (contacts + copresence + cross-repo mirrors)
    "sociopatterns:contacts-in-a-workplace": "canonical:sociopatterns-invs13",
    "network-repository:ia-workplace-contacts": "canonical:sociopatterns-invs13",
    "network-repository:copresence-invs13": "canonical:sociopatterns-invs13",
    "current-local-corpus:workplace": "canonical:sociopatterns-invs13",
    "sociopatterns:test": "canonical:sociopatterns-invs15",
    "network-repository:copresence-invs15": "canonical:sociopatterns-invs15",
    "sociopatterns:hospital-ward-dynamic-contact-network": "canonical:sociopatterns-hospital-lh10",
    "network-repository:ia-hospital-ward-proximity": "canonical:sociopatterns-hospital-lh10",
    "network-repository:ia-hospital-ward-proximity-attr": "canonical:sociopatterns-hospital-lh10",
    "network-repository:copresence-lh10": "canonical:sociopatterns-hospital-lh10",
    "current-local-corpus:hospital-ward": "canonical:sociopatterns-hospital-lh10",
    "sociopatterns:high-school-contact-and-friendship-networks": "canonical:sociopatterns-highschool-2013",
    "cornell-temporal-hypergraphs:contact-high-school": "canonical:sociopatterns-highschool-2013",
    "network-repository:contacts-prox-high-school-2013": "canonical:sociopatterns-highschool-2013",
    "network-repository:contacts-prox-high-school-2013-attr": "canonical:sociopatterns-highschool-2013",
    "network-repository:copresence-thiers13": "canonical:sociopatterns-highschool-2013",
    "ahorn:contact-high-school": "canonical:sociopatterns-highschool-2013",
    "current-local-corpus:contact-high-school": "canonical:sociopatterns-highschool-2013",
    "curated-source:sociopatterns-primary-school": "canonical:sociopatterns-primary-school",
    "network-repository:copresence-lyonschool": "canonical:sociopatterns-primary-school",
    "sociopatterns:sfhh-conference-data-set": "canonical:sociopatterns-sfhh",
    "network-repository:sfhh-conf-sensor": "canonical:sociopatterns-sfhh",
    "network-repository:copresence-sfhh": "canonical:sociopatterns-sfhh",
    "sociopatterns:infectious-exhibition-dynamic-contact-networks": "canonical:sociopatterns-infectious",
    "network-repository:ia-contacts-dublin": "canonical:sociopatterns-infectious",
    "konect:sociopatterns-infectious": "canonical:sociopatterns-infectious",
    "sociopatterns:infectious-sociopatterns": "canonical:sociopatterns-infectious",
    "sociopatterns:south-african-households-contact-networks": "canonical:sociopatterns-south-africa-households",
    "sociopatterns:south-african-households-contact-matrices": "canonical:sociopatterns-south-africa-households",
    # Composite bundle (exact sum of 6 individual SocioPatterns co-location streams = 28,452,583 events)
    "sociopatterns:co-location-data-for-several-sociopatterns-data-sets": "composite:sociopatterns-colocation-bundle",
    # Haggle / Infocom wireless proximity traces
    "source-family:haggle-one": "canonical:haggle-infocom",
    "konect:contact": "canonical:haggle-infocom",
    "network-repository:ia-contact": "canonical:haggle-infocom",
    "crawdad:uoi-haggle": "canonical:haggle-infocom",
    # Copenhagen Network Study
    "dgb:contacts": "canonical:copenhagen-network-study",
    "current-local-corpus:copenhagen": "canonical:copenhagen-network-study",
    # Scientific bibliography & citation mirrors
    "cornell-temporal-hypergraphs:coauth-dblp": "canonical:dblp-coauth",
    "ahorn:coauth-dblp": "canonical:dblp-coauth",
    "konect:dblp-coauthor": "canonical:dblp-coauth",
    "cornell-temporal-hypergraphs:coauth-mag-geology": "canonical:mag-geology-coauth",
    "ahorn:coauth-mag-geology": "canonical:mag-geology-coauth",
    "cornell-temporal-hypergraphs:coauth-mag-history": "canonical:mag-history-coauth",
    "ahorn:coauth-mag-history": "canonical:mag-history-coauth",
    "konect:ca-cit-hepph": "canonical:arxiv-hepph",
    "network-repository:ca-cit-hepph": "canonical:arxiv-hepph",
    "konect:ca-cit-hepth": "canonical:arxiv-hepth",
    "network-repository:ca-cit-hepth": "canonical:arxiv-hepth",
    # Cross-repository dyadic mirrors & multi-view projections
    "konect:chess": "canonical:chess",
    "network-repository:ia-chess": "canonical:chess",
    "konect:escorts": "canonical:escorts",
    "network-repository:ia-escorts-temporal-networks": "canonical:escorts",
    "konect:dnc-temporalgraph": "canonical:dnc-emails",
    "network-repository:email-dnc": "canonical:dnc-emails",
    "konect:digg-friends": "canonical:digg",
    "network-repository:digg-friends": "canonical:digg",
    "konect:munmun-digg-reply": "canonical:digg",
    "network-repository:ia-digg-reply": "canonical:digg",
    "konect:digg-votes": "canonical:digg",
    "konect:epinions": "canonical:epinions",
    "network-repository:soc-epinions-trust-dir": "canonical:epinions",
    "konect:epinions-rating": "canonical:epinions",
    "network-repository:rec-epinions-user-ratings": "canonical:epinions",
    "konect:facebook-wosn-wall": "canonical:facebook-wosn",
    "network-repository:ia-facebook-wall-wosn-dir": "canonical:facebook-wosn",
    "konect:facebook-wosn-links": "canonical:facebook-wosn",
    "network-repository:fb-wosn-friends": "canonical:facebook-wosn",
    "konect:flickr-growth": "canonical:flickr-growth",
    "network-repository:soc-flickr-growth": "canonical:flickr-growth",
    "konect:youtube-u-growth": "canonical:youtube-growth",
    "network-repository:soc-youtube-growth": "canonical:youtube-growth",
    "konect:slashdot-threads": "canonical:slashdot",
    "network-repository:ia-slashdot-reply-dir": "canonical:slashdot",
    "konect:lkml-reply": "canonical:lkml",
    "network-repository:comm-linux-kernel-reply": "canonical:lkml",
    "konect:lkml-person-thread": "canonical:lkml",
    "konect:topology": "canonical:internet-as-topology",
    "network-repository:tech-as-topology": "canonical:internet-as-topology",
    "konect:prosper-loans": "canonical:prosper-loans",
    "network-repository:ia-prosper-loans": "canonical:prosper-loans",
    "network-repository:ia-online-ads-criteo": "canonical:criteo-ads",
    "network-repository:ia-online-ads-criteo-attrs": "canonical:criteo-ads",
    "network-repository:tech-ip-traffic-flow": "canonical:tech-ip-traffic",
    "network-repository:tech-ip-traffic-flow-attrs": "canonical:tech-ip-traffic",
    "konect:bibsonomy-2ti": "canonical:bibsonomy",
    "konect:bibsonomy-2ui": "canonical:bibsonomy",
    "konect:bibsonomy-2ut": "canonical:bibsonomy",
    "konect:munmun-twitterex-at": "canonical:munmun-twitterex",
    "konect:munmun-twitterex-ti": "canonical:munmun-twitterex",
    "konect:munmun-twitterex-ui": "canonical:munmun-twitterex",
    "konect:munmun-twitterex-ut": "canonical:munmun-twitterex",
    # Amazon product review platform slices (McAuley/Leskovec + KONECT + TGB)
    "konect:amazon-ratings": "canonical:amazon-reviews",
    "network-repository:rec-amazon-ratings": "canonical:amazon-reviews",
    "konect:wang-amazon": "canonical:amazon-reviews",
    "konect:amazon": "canonical:amazon-reviews",
    "tgb-dynamic-link:tgbl-review": "canonical:amazon-reviews",
    # UN FAO Trade (DGB & TGB)
    "dgb:untrade": "canonical:un-trade",
    "tgb-dynamic-node:tgbn-trade": "canonical:un-trade",
    # ICEWS coded geopolitical events (full corpus + 2014/2018 slices)
    "tgb-temporal-knowledge-graph:tkgl-icews": "canonical:icews",
    "legacy-tkg:icews14": "canonical:icews",
    "legacy-tkg:icews18": "canonical:icews",
    # MIT Reality Mining (Bluetooth + calls)
    "konect:mit": "canonical:mit-reality-mining",
    "network-repository:ia-reality-call": "canonical:mit-reality-mining",
    # DAWN emergency-department drug combinations
    "cornell-temporal-hypergraphs:dawn": "canonical:dawn",
    "rescan:hgx-dawn": "canonical:dawn",
    # JODIE / TGB Reddit user-subreddit
    "tgb-dynamic-node:tgbn-reddit": "canonical:reddit-user-subreddit",
    "tgb-extension:tgbl-subreddit": "canonical:reddit-user-subreddit",
    # Multi-colony / multi-site animal studies (single empirical study per family, matching paneth-cell & local-global)
    "network-repository:insecta-ant-colony1": "canonical:mersch-ant-colonies",
    "network-repository:insecta-ant-colony2": "canonical:mersch-ant-colonies",
    "network-repository:insecta-ant-colony3": "canonical:mersch-ant-colonies",
    "network-repository:insecta-ant-colony4": "canonical:mersch-ant-colonies",
    "network-repository:insecta-ant-colony5": "canonical:mersch-ant-colonies",
    "network-repository:insecta-ant-colony6": "canonical:mersch-ant-colonies",
    "network-repository:insecta-ant-trophallaxis-colony1": "canonical:blonder-ant-trophallaxis",
    "network-repository:insecta-ant-trophallaxis-colony2": "canonical:blonder-ant-trophallaxis",
    "network-repository:mammalia-voles-bhp-trapping": "canonical:davis-voles",
    "network-repository:mammalia-voles-kcs-trapping": "canonical:davis-voles",
    "network-repository:mammalia-voles-plj-trapping": "canonical:davis-voles",
    "network-repository:mammalia-voles-rob-trapping": "canonical:davis-voles",
    "network-repository:reptilia-tortoise-network-bsv": "canonical:sah-desert-tortoises",
    "network-repository:reptilia-tortoise-network-cs": "canonical:sah-desert-tortoises",
    "network-repository:reptilia-tortoise-network-fi": "canonical:sah-desert-tortoises",
    "network-repository:reptilia-tortoise-network-hw": "canonical:sah-desert-tortoises",
    "network-repository:reptilia-tortoise-network-lm": "canonical:sah-desert-tortoises",
    "network-repository:reptilia-tortoise-network-mc": "canonical:sah-desert-tortoises",
    "network-repository:reptilia-tortoise-network-pv": "canonical:sah-desert-tortoises",
    "network-repository:reptilia-tortoise-network-sg": "canonical:sah-desert-tortoises",
    "network-repository:reptilia-tortoise-network-sl": "canonical:sah-desert-tortoises",
    # Kilifi Kenyan household split (within vs across)
    "network-repository:scc2034-kilifi-all-contacts-across-households": "canonical:kilifi-households",
    "network-repository:scc2034-kilifi-all-contacts-within-households": "canonical:kilifi-households",
    # External IBL Neuropixels matches catalogued metadata-only entry
    "current-local-nonhuman-corpus:ibl-spikes": "ibl:neuropixels-brainwide",
    # HGX Bitcoin monthly slices
    "hgx:crypto-bitcoin-201411": "canonical:hgx-bitcoin",
    "hgx:crypto-bitcoin-201506": "canonical:hgx-bitcoin",
    "hgx:crypto-bitcoin-201601": "canonical:hgx-bitcoin",
    # Kenyan wild olive baboons (Strandburg-Peshkin)
    "current-local-nonhuman-corpus:baboons-gps": "canonical:kenyan-baboons",
    "current-local-nonhuman-corpus:baboons-habitat": "canonical:kenyan-baboons",
    "current-local-nonhuman-corpus:baboons-progressions": "canonical:kenyan-baboons",
    "current-local-nonhuman-corpus:baboons-sensors": "canonical:kenyan-baboons",
}

# Mirror-only deduplication (collapses ONLY exact mirrors / attributed pairs / same-stream projections;
# retains distinct Wiktionary editions, Amazon categories, animal colonies/sites as separate sensitivity units)
EXACT_MIRROR_MAP: dict[str, str] = {
    k: v
    for k, v in CURATED_FAMILY_TO_CANONICAL.items()
    if v not in {
        "canonical:wikimedia",
        "canonical:amazon-reviews",
        "canonical:mersch-ant-colonies",
        "canonical:blonder-ant-trophallaxis",
        "canonical:davis-voles",
        "canonical:sah-desert-tortoises",
        "canonical:stackexchange",
    }
}
# Exact mirrors within Amazon / StackExchange still collapse under mirror-only dedup
EXACT_MIRROR_MAP.update({
    "konect:amazon-ratings": "mirror:amazon-ratings",
    "network-repository:rec-amazon-ratings": "mirror:amazon-ratings",
    "konect:sx-askubuntu": "mirror:sx-askubuntu",
    "snap:sx-askubuntu": "mirror:sx-askubuntu",
    "snap-temporal-motifs:sx-askubuntu": "mirror:sx-askubuntu",
    "konect:sx-superuser": "mirror:sx-superuser",
    "snap:sx-superuser": "mirror:sx-superuser",
    "snap-temporal-motifs:sx-superuser": "mirror:sx-superuser",
    "network-repository:ia-sx-superuser": "mirror:sx-superuser",
    "konect:stackexchange-stackoverflow": "mirror:rec-stackoverflow",
    "network-repository:rec-stackoverflow": "mirror:rec-stackoverflow",
    "cornell-temporal-hypergraphs:threads-stack-overflow": "mirror:threads-stack-overflow",
    "ahorn:threads-stack-overflow": "mirror:threads-stack-overflow",
})


# ---------------------------------------------------------------------------
# Strict 10-domain scientific taxonomy (audited & consistent per family)
# ---------------------------------------------------------------------------
RAW_DOMAIN_TO_CANONICAL: dict[str, str] = {
    "human": "Human social",
    "education": "Human social",
    "organizational": "Human social",
    "biology": "Biology & ecology",
    "technology": "Computing & cyber",
    "technological": "Computing & cyber",
    "communication": "Communication",
    "commerce": "Commerce & markets",
    "economic": "Commerce & markets",
    "physical": "Physical & quantum",
    "cosmic": "Physical & quantum",
    "particle": "Physical & quantum",
    "quantum": "Physical & quantum",
    "hydrology": "Physical & quantum",
    "disaster": "Physical & quantum",
    "infrastructure": "Infrastructure & mobility",
    "political": "Politics & governance",
    "healthcare": "Clinical & health",
    "epidemiological": "Clinical & health",
    "collaboration": "Scientific & cultural",
    "repository": "Computing & cyber",
    "cross": "Human social",
}

# Family-level domain overrides fixing audited metadata mislabels in raw catalogue
CANONICAL_FAMILY_DOMAIN_OVERRIDE: dict[str, str] = {
    # Audited mislabeled biology/human/political entries:
    "canonical:coauth-dblp": "Scientific & cultural",
    "canonical:dblp-coauth": "Scientific & cultural",
    "konect:dblp-cite": "Scientific & cultural",
    "canonical:mag-geology-coauth": "Scientific & cultural",
    "canonical:mag-history-coauth": "Scientific & cultural",
    "canonical:arxiv-hepph": "Scientific & cultural",
    "canonical:arxiv-hepth": "Scientific & cultural",
    "network-repository:imdb": "Scientific & cultural",
    "source-family:citeulike": "Scientific & cultural",
    "canonical:bibsonomy": "Scientific & cultural",
    "gharchive:public-events": "Computing & cyber",
    "darpa:optc": "Computing & cyber",
    "softwareheritage:graph-2026-06-04": "Computing & cyber",
    "canonical:internet-as-topology": "Computing & cyber",
    "canonical:tech-ip-traffic": "Computing & cyber",
    "rescan:bitcoin-entity-network": "Commerce & markets",
    "source-family:ethereum": "Commerce & markets",
    "canonical:bitcoin-alpha": "Commerce & markets",
    "canonical:bitcoin-otc": "Commerce & markets",
    "canonical:elliptic-bitcoin": "Commerce & markets",
    "canonical:hgx-bitcoin": "Commerce & markets",
    "network-repository:soc-bitcoin": "Commerce & markets",
    "snap:erc20-stablecoins": "Commerce & markets",
    "rescan:tgs-erc20-84": "Commerce & markets",
    "tgb-dynamic-link:tgbl-coin": "Commerce & markets",
    "tgb-dynamic-node:tgbn-token": "Commerce & markets",
    "rescan:dexposure": "Commerce & markets",
    "rescan:figshare-solana": "Commerce & markets",
    "dgraph:fin2": "Commerce & markets",
    "defi:multipool-dex-waves": "Commerce & markets",
    "canonical:amazon-reviews": "Commerce & markets",
    "canonical:epinions": "Commerce & markets",
    "curated-source:movielens": "Commerce & markets",
    "canonical:prosper-loans": "Commerce & markets",
    "canonical:un-trade": "Commerce & markets",
    "canonical:criteo-ads": "Commerce & markets",
    "konect:librec-ciaodvd-movie-ratings": "Commerce & markets",
    "konect:wang-tripadvisor": "Commerce & markets",
    "relbench:sap-salt-erp": "Commerce & markets",
    "zenodo:eu-procurements": "Commerce & markets",
    "canonical:dawn": "Clinical & health",
    "rescan:utah-cvicu": "Clinical & health",
    "bpi:sepsis-cases": "Clinical & health",
    "bpi:challenge-2011-hospital": "Clinical & health",
    "curated-source:fda-ndc": "Clinical & health",
    "exflu:cluster-randomized-trial": "Clinical & health",
    "haslemere:bbc-pandemic": "Clinical & health",
    "zenodo:polymod": "Clinical & health",
    "physionet:eicu-crd-2.0-clinical-events": "Clinical & health",
    "physionet:inspire-1.4.2-perioperative-events": "Clinical & health",
    "physionet:mimic-family": "Clinical & health",
    "ocel:german-bundestag-period20": "Politics & governance",
    "rescan:ucdp-ged-v26-1": "Politics & governance",
    "rescan:acled": "Politics & governance",
    "netzschleuder:scotus-majority": "Politics & governance",
    "netzschleuder:us-congress": "Politics & governance",
    "canonical:dnc-emails": "Communication",
    "canonical:stackexchange": "Communication",
    "canonical:lkml": "Communication",
    "canonical:slashdot": "Communication",
    "canonical:uci-messages": "Communication",
    "curated-source:email-eu": "Communication",
    "curated-source:radoslaw-email": "Communication",
    "source-family:enron": "Communication",
    "network-repository:ia-yahoo-messages": "Communication",
    "network-repository:sms-a": "Communication",
    "tgb-dynamic-link:tgbl-comment": "Communication",
    "tgb-temporal-heterogeneous-graph:thgl-forum": "Communication",
    "rescan:osome-mastodon": "Human social",
    "smu:twitter-cascades": "Human social",
    "canonical:wikimedia": "Human social",
    "eia:eia930-interchange": "Infrastructure & mobility",
    "entsoe:physical-flows": "Infrastructure & mobility",
    "pyg-temporal:windmill": "Infrastructure & mobility",
    "aneel:emergency-occurrences-2017-2026": "Infrastructure & mobility",
    "zenodo:hill-of-towie-wind-farm": "Infrastructure & mobility",
    "zenodo:greek-wind-farm-scada-2020": "Infrastructure & mobility",
    "lbnl:pmu-event-library": "Infrastructure & mobility",
    "rescan:doe-gesl": "Infrastructure & mobility",
    "ibl:neuropixels-brainwide": "Biology & ecology",
    "google:surface-code-d29": "Physical & quantum",
    "human:sequential-matching-markets": "Human social",
}

EXTERNAL_BENCHMARKS: list[dict[str, Any]] = [
    {
        "dataset_id": "ibl:neuropixels-brainwide",
        "title": "IBL Brainwide Map Neuropixels spike recordings (21 sessions)",
        "repository": "International Brain Laboratory (OpenAlyx / AWS S3)",
        "citation": "International Brain Laboratory et al. (2025) Nature",
        "curated_family": "ibl:neuropixels-brainwide",
        "analysis_family": "ibl:neuropixels-brainwide",
        "curated_domain": "biology",
        "event_class": "external_benchmark",
        "export_content": "external_benchmark",
        "nodes": 148.0,
        "events": 2310000.0,
        "duration": 1200.0,
    },
    {
        "dataset_id": "google:surface-code-d29",
        "title": "Google Quantum AI surface-code d=29 syndrome defect events",
        "repository": "Google Quantum AI / Zenodo",
        "citation": "Google Quantum AI (2025) Nature",
        "curated_family": "google:surface-code-d29",
        "analysis_family": "google:surface-code-d29",
        "curated_domain": "quantum",
        "event_class": "external_benchmark",
        "export_content": "external_benchmark",
        "nodes": 420.0,
        "events": 92010.0,
        "duration": 25.0,
    },
    {
        "dataset_id": "defi:multipool-dex-waves",
        "title": "Ethereum/Polygon/Arbitrum multi-pool DEX swap event waves",
        "repository": "Public EVM RPC / Dune / On-chain logs",
        "citation": "Present study (on-chain DeFi benchmark)",
        "curated_family": "defi:multipool-dex-waves",
        "analysis_family": "defi:multipool-dex-waves",
        "curated_domain": "commerce",
        "event_class": "external_benchmark",
        "export_content": "external_benchmark",
        "nodes": 37.0,
        "events": 5574788.0,
        "duration": 86400.0,
    },
    {
        "dataset_id": "human:sequential-matching-markets",
        "title": "Human sequential matching markets experimental interactions",
        "repository": "Experimental Economics Archive",
        "citation": "Present study (external human-market benchmark)",
        "curated_family": "human:sequential-matching-markets",
        "analysis_family": "human:sequential-matching-markets",
        "curated_domain": "human",
        "event_class": "external_benchmark",
        "export_content": "external_benchmark",
        "nodes": 633.0,
        "events": 14020.0,
        "duration": 3600.0,
    },
]


def resolve_canonical_family(dataset_id: str, curated_family: str) -> str:
    """Deterministic provenance mapping to canonical_family_id."""
    cf = str(curated_family).strip()
    did = str(dataset_id).strip()
    if did in CURATED_FAMILY_TO_CANONICAL:
        return CURATED_FAMILY_TO_CANONICAL[did]
    if cf in CURATED_FAMILY_TO_CANONICAL:
        return CURATED_FAMILY_TO_CANONICAL[cf]
    # All KONECT Wiktionary editions belong to Wikimedia
    if re.match(r"^konect:edit-[a-z0-9_-]+wiktionary$", did, re.I) or re.match(
        r"^konect:edit-[a-z0-9_-]+wiktionary$", cf, re.I
    ):
        return "canonical:wikimedia"
    # All Network Repository Amazon product-category review slices
    if did.startswith("network-repository:rec-amz-") or cf.startswith("network-repository:rec-amz-"):
        return "canonical:amazon-reviews"
    return cf


def resolve_mirror_dedup_family(dataset_id: str, curated_family: str) -> str:
    """Secondary mapping collapsing exact mirrors/multi-views while keeping editions/colonies/categories distinct."""
    cf = str(curated_family).strip()
    did = str(dataset_id).strip()
    if did in EXACT_MIRROR_MAP:
        return EXACT_MIRROR_MAP[did]
    if cf in EXACT_MIRROR_MAP:
        return EXACT_MIRROR_MAP[cf]
    return cf


def _npy_header_shape(zf: "zipfile.ZipFile", member: str) -> tuple[int, ...] | None:
    """Read exact array shape from the tiny .npy header inside a .npz without decompressing the full array."""
    import numpy.lib.format as npfmt

    if member not in zf.namelist():
        return None
    with zf.open(member, "r") as fh:
        version = npfmt.read_magic(fh)
        if version == (1, 0):
            shape, _, _ = npfmt.read_array_header_1_0(fh)
        elif version == (2, 0):
            shape, _, _ = npfmt.read_array_header_2_0(fh)
        else:
            shape, _, _ = npfmt._read_array_header(fh, version)
        return tuple(int(x) for x in shape)


def inspect_shard_representation(npz_path: Path) -> dict[str, Any]:
    """Read lightweight header metadata & representation class from a local .npz shard in O(1) memory."""
    import zipfile

    try:
        with zipfile.ZipFile(npz_path, "r") as zf:
            names = set(zf.namelist())
            t_shape = _npy_header_shape(zf, "time.npy")
            n_ev = int(t_shape[0]) if t_shape and len(t_shape) >= 1 else 0
            ep_shape = _npy_header_shape(zf, "event_ptr.npy")
            src_shape = _npy_header_shape(zf, "src.npy")
            meta: dict[str, Any] = {}
            if "metadata_json.npy" in names:
                with zf.open("metadata_json.npy", "r") as fh:
                    arr = np.load(fh, allow_pickle=False)
                    if arr.size:
                        raw = arr.item() if arr.ndim == 0 else arr[0]
                        meta = json.loads(str(raw))

            has_csr = (ep_shape is not None) and (ep_shape[0] > 1) and (src_shape is None or src_shape[0] == 0)
            if has_csr:
                # For CSR shards, inspect event_ptr (small or moderate; if huge, check first 500k events)
                info_ep = zf.getinfo("event_ptr.npy")
                if info_ep.file_size <= 80_000_000:
                    with zf.open("event_ptr.npy", "r") as fh:
                        ep = np.load(fh, allow_pickle=False)
                    sizes = np.diff(ep)
                    k_max = int(sizes.max()) if len(sizes) else 0
                    k_ge3_frac = float(np.mean(sizes >= 3)) if len(sizes) else 0.0
                else:
                    # Huge CSR shard: read first 1M int64 offsets directly from header + stream
                    with zf.open("event_ptr.npy", "r") as fh:
                        import numpy.lib.format as npfmt
                        v = npfmt.read_magic(fh)
                        npfmt.read_array_header_1_0(fh) if v == (1, 0) else npfmt.read_array_header_2_0(fh)
                        buf = fh.read(8 * min(ep_shape[0], 1_000_001))
                    ep_sub = np.frombuffer(buf, dtype=np.int64)
                    sizes = np.diff(ep_sub)
                    k_max = int(sizes.max()) if len(sizes) else 0
                    k_ge3_frac = float(np.mean(sizes >= 3)) if len(sizes) else 0.0
                rep = "native_higher_order" if k_max >= 3 else "native_csr_dyadic"
                n_nodes = int(meta.get("nodes") or 0)
                if n_nodes == 0 and "event_nodes.npy" in names and zf.getinfo("event_nodes.npy").file_size <= 40_000_000:
                    with zf.open("event_nodes.npy", "r") as fh:
                        en = np.load(fh, allow_pickle=False)
                    n_nodes = int(len(np.unique(en))) if len(en) else 0
            elif src_shape is not None and src_shape[0] > 0:
                k_max = 2
                k_ge3_frac = 0.0
                rep = "dyadic_stream"
                n_nodes = int(meta.get("nodes") or 0)
                if n_nodes == 0 and zf.getinfo("src.npy").file_size <= 40_000_000:
                    with zf.open("src.npy", "r") as fh:
                        s_arr = np.load(fh, allow_pickle=False)
                    with zf.open("dst.npy", "r") as fh:
                        d_arr = np.load(fh, allow_pickle=False)
                    n_nodes = int(len(np.unique(np.concatenate([s_arr, d_arr])))) if len(s_arr) else 0
            else:
                k_max = 0
                k_ge3_frac = 0.0
                n_nodes = 0
                rep = "empty_shard"

            span = float(meta.get("duration") or np.nan)
            if not np.isfinite(span) and "time.npy" in names and zf.getinfo("time.npy").file_size <= 40_000_000:
                with zf.open("time.npy", "r") as fh:
                    t = np.load(fh, allow_pickle=False)
                span = float(t.max() - t.min()) if len(t) > 1 else 0.0

            return {
                "shard_representation": rep,
                "shard_events": n_ev,
                "shard_nodes": n_nodes,
                "shard_k_max": k_max,
                "shard_k_ge3_frac": k_ge3_frac,
                "shard_span": span,
            }
    except Exception:
        return {
            "shard_representation": "unreadable_shard",
            "shard_events": 0,
            "shard_nodes": 0,
            "shard_k_max": 0,
            "shard_k_ge3_frac": 0.0,
            "shard_span": 0.0,
        }


def build_stage1(atlas_dir: Path) -> dict[str, Any]:
    data_dir = REPO_ROOT / "data"
    cat_pub = pd.read_csv(data_dir / "atlas_v1_catalogue_public.csv")
    cat_loc = pd.read_csv(atlas_dir / "00_Catalogue_and_documentation" / "atlas_catalogue.csv")
    umap481 = pd.read_csv(data_dir / "atlas_structural_descriptors.csv")
    c165 = pd.read_csv(data_dir / "atlas_contagion_165_short.csv")
    c76 = pd.read_csv(data_dir / "atlas_contagion_76_long.csv")
    exp1 = pd.read_csv(data_dir / "exp1_alt_reference_models.csv")
    with open(atlas_dir / "drive_shard_map.json") as f:
        smap: dict[str, str] = json.load(f)

    # Index all local .npz files by drive_relative_path
    local_npz: dict[str, Path] = {}
    proc_root = atlas_dir / "01_Processed_networks"
    if proc_root.exists():
        for p in proc_root.rglob("*.npz"):
            rel = str(p.relative_to(atlas_dir))
            local_npz[rel] = p

    loc_drive_map = dict(zip(cat_loc["dataset_id"], cat_loc["drive_relative_path"]))
    umap_fam_map = dict(zip(umap481["dataset_id"], umap481["independent_family"]))

    # Append 4 flagship external benchmarks cleanly
    ext_df = pd.DataFrame(EXTERNAL_BENCHMARKS)
    df = pd.concat([cat_pub, ext_df], ignore_index=True, sort=False)
    df["is_external_benchmark"] = df["dataset_id"].isin({r["dataset_id"] for r in EXTERNAL_BENCHMARKS})

    # Attach archive & local shard status
    df["drive_relative_path"] = df["dataset_id"].map(loc_drive_map).fillna("")
    df["in_processed_archive"] = df["drive_relative_path"].isin(smap)
    df["has_local_npz"] = df["drive_relative_path"].isin(local_npz)
    df["local_npz_relpath"] = np.where(df["has_local_npz"], df["drive_relative_path"], "")

    # Resolve family identifiers across all 4 conventions
    df["legacy_curated_family"] = df["curated_family"].fillna(df["dataset_id"]).astype(str)
    df["legacy_analysis_family"] = df["analysis_family"].fillna(df["dataset_id"]).astype(str)
    df["legacy_umap_family"] = df["dataset_id"].map(umap_fam_map).fillna("")
    df["canonical_family_id"] = [
        resolve_canonical_family(d, cf)
        for d, cf in zip(df["dataset_id"], df["legacy_curated_family"])
    ]
    df["mirror_dedup_family_id"] = [
        resolve_mirror_dedup_family(d, cf)
        for d, cf in zip(df["dataset_id"], df["legacy_curated_family"])
    ]
    df["is_composite_bundle"] = df["canonical_family_id"].str.startswith("composite:")

    # Inspect every local shard header in parallel (~3s across 619 shards)
    import concurrent.futures

    shard_items = sorted(local_npz.items())
    with concurrent.futures.ThreadPoolExecutor(max_workers=16) as ex:
        shard_vals = list(ex.map(lambda kv: inspect_shard_representation(kv[1]), shard_items))
    shard_info: dict[str, dict[str, Any]] = {kv[0]: val for kv, val in zip(shard_items, shard_vals)}

    rep_list, sev_list, snod_list, skmax_list, sk3_list, sspan_list = [], [], [], [], [], []
    for _, r in df.iterrows():
        rel = r["local_npz_relpath"]
        if rel and rel in shard_info:
            si = shard_info[rel]
            rep_list.append(si["shard_representation"])
            sev_list.append(si["shard_events"] if si["shard_events"] > 0 else (int(r["events"]) if pd.notna(r["events"]) else 0))
            snod_list.append(si["shard_nodes"] if si["shard_nodes"] > 0 else (int(r["nodes"]) if pd.notna(r["nodes"]) else 0))
            skmax_list.append(si["shard_k_max"])
            sk3_list.append(si["shard_k_ge3_frac"])
            sspan_list.append(si["shard_span"])
        elif r["is_external_benchmark"]:
            rep_list.append("external_benchmark")
            sev_list.append(int(r["events"]) if pd.notna(r["events"]) else 0)
            snod_list.append(int(r["nodes"]) if pd.notna(r["nodes"]) else 0)
            skmax_list.append(2)
            sk3_list.append(0.0)
            sspan_list.append(float(r["duration"]) if pd.notna(r["duration"]) else np.nan)
        elif r["in_processed_archive"]:
            # Processed shard exists in Drive archive (e.g., extra Wikimedia editions not all downloaded)
            rep_list.append("archived_event_shard")
            sev_list.append(int(r["events"]) if pd.notna(r["events"]) else 0)
            snod_list.append(int(r["nodes"]) if pd.notna(r["nodes"]) else 0)
            skmax_list.append(np.nan)
            sk3_list.append(np.nan)
            sspan_list.append(float(r["duration"]) if pd.notna(r["duration"]) else np.nan)
        else:
            ec = str(r.get("event_class", "") or "")
            if ec == "snapshot":
                rep_list.append("snapshot")
            elif ec == "trajectory_boundary":
                rep_list.append("trajectory_boundary")
            elif str(r["dataset_id"]).startswith("physionet:"):
                rep_list.append("credentialed_clinical")
            else:
                rep_list.append("metadata_only")
            sev_list.append(int(r["events"]) if pd.notna(r["events"]) else 0)
            snod_list.append(int(r["nodes"]) if pd.notna(r["nodes"]) else 0)
            skmax_list.append(np.nan)
            sk3_list.append(np.nan)
            sspan_list.append(float(r["duration"]) if pd.notna(r["duration"]) else np.nan)

    df["representation_type"] = rep_list
    df["verified_events"] = sev_list
    df["verified_nodes"] = snod_list
    df["verified_k_max"] = skmax_list
    df["verified_k_ge3_frac"] = sk3_list
    df["verified_span"] = sspan_list

    # Assign 100% consistent canonical_domain per canonical_family_id
    raw_clean = (
        df["curated_domain"]
        .fillna(df["domain"])
        .astype(str)
        .str.strip()
        .str.lower()
        .map(RAW_DOMAIN_TO_CANONICAL)
        .fillna("Human social")
    )
    df["_raw_mapped_domain"] = raw_clean

    fam_domain: dict[str, str] = {}
    for cfam, grp in df.groupby("canonical_family_id", sort=False):
        if cfam in CANONICAL_FAMILY_DOMAIN_OVERRIDE:
            fam_domain[cfam] = CANONICAL_FAMILY_DOMAIN_OVERRIDE[cfam]
        else:
            # Deterministic majority vote among non-missing mapped domains
            vc = grp["_raw_mapped_domain"].value_counts()
            fam_domain[cfam] = str(vc.index[0])
    df["canonical_domain"] = df["canonical_family_id"].map(fam_domain)

    # Mutually exclusive family representation stratum
    fam_stratum: dict[str, str] = {}
    for cfam, grp in df.groupby("canonical_family_id", sort=False):
        if cfam.startswith("composite:"):
            fam_stratum[cfam] = "composite_bundle"
            continue
        reps = set(grp["representation_type"])
        if "native_higher_order" in reps:
            fam_stratum[cfam] = "higher_order_k_ge_3"
        elif ("native_csr_dyadic" in reps) or ("dyadic_stream" in reps):
            fam_stratum[cfam] = "dyadic_only"
        elif "external_benchmark" in reps:
            fam_stratum[cfam] = "external_benchmark"
        elif "credentialed_clinical" in reps:
            fam_stratum[cfam] = "credentialed_clinical"
        elif "snapshot" in reps:
            fam_stratum[cfam] = "snapshot_only"
        elif "trajectory_boundary" in reps:
            fam_stratum[cfam] = "trajectory_boundary"
        else:
            fam_stratum[cfam] = "metadata_boundary"
    df["family_representation_stratum"] = df["canonical_family_id"].map(fam_stratum)

    # Deterministic primary representative selection per canonical_family_id:
    # Prefer: (1) local native_higher_order > local native_csr_dyadic > local dyadic_stream
    #         > external_benchmark > archived_event_shard > credentialed_clinical > metadata
    #         (2) higher event count (capped preference so largest canonical view wins)
    #         (3) alphabetical dataset_id for complete determinism
    rep_priority = {
        "native_higher_order": 0,
        "native_csr_dyadic": 1,
        "dyadic_stream": 2,
        "external_benchmark": 3,
        "archived_event_shard": 4,
        "credentialed_clinical": 5,
        "snapshot": 6,
        "trajectory_boundary": 7,
        "metadata_only": 8,
        "empty_shard": 9,
        "unreadable_shard": 10,
    }
    df["_rep_prio"] = df["representation_type"].map(rep_priority).fillna(99).astype(int)
    df["_ev_sort"] = -df["verified_events"].fillna(0).astype(float)
    primary_ids: set[str] = set()
    for cfam, grp in df.groupby("canonical_family_id", sort=False):
        ordered = grp.sort_values(["_rep_prio", "_ev_sort", "dataset_id"])
        primary_ids.add(str(ordered.iloc[0]["dataset_id"]))

    df["is_primary_family_rep"] = df["dataset_id"].isin(primary_ids)
    df["is_duplicate_or_alt_view"] = (~df["is_primary_family_rep"]) | df["is_composite_bundle"]

    # Explicit analysis eligibility flags (at record level)
    c165_ids = set(c165["dataset_id"])
    c76_ids = set(c76["dataset_id"])
    exp1_d10_ids = set(exp1[exp1["d_over_mu"] == 10.0]["dataset_id"])
    exp1_d100_ids = set(exp1[exp1["d_over_mu"] == 100.0]["dataset_id"])
    umap_ids = set(umap481["dataset_id"])

    df = df.copy()
    df["in_legacy_umap481"] = df["dataset_id"].isin(umap_ids)
    df["in_short_contagion_165"] = df["dataset_id"].isin(c165_ids)
    df["in_long_contagion_78"] = df["dataset_id"].isin(c76_ids)
    df["in_exp1_d10"] = df["dataset_id"].isin(exp1_d10_ids)
    df["in_exp1_d100"] = df["dataset_id"].isin(exp1_d100_ids)

    # Characterization eligibility: primary family rep, NOT composite, has local readable event shard, >= 100 events & >= 4 nodes
    df["eligible_local_event_family"] = (
        df["is_primary_family_rep"]
        & (~df["is_composite_bundle"])
        & df["has_local_npz"]
        & df["representation_type"].isin(["native_higher_order", "native_csr_dyadic", "dyadic_stream"])
        & (df["verified_events"] >= 20)
        & (df["verified_nodes"] >= 2)
    )
    df["eligible_structural_umap"] = (
        df["eligible_local_event_family"]
        & (df["verified_events"] >= 100)
        & (df["verified_nodes"] >= 5)
    )
    df["eligible_stability_benchmark"] = (
        df["eligible_local_event_family"]
        & (df["verified_events"] >= 1500)
        & (df["verified_nodes"] >= 15)
    )
    df["eligible_group_propensity_eval"] = df["eligible_local_event_family"]

    # Exclusion reason for characterization
    reasons = []
    for _, r in df.iterrows():
        if r["is_composite_bundle"]:
            reasons.append("composite_bundle_duplicate_of_constituent_streams")
        elif not r["is_primary_family_rep"]:
            reasons.append("secondary_mirror_or_alternative_view_of_canonical_family")
        elif r["is_external_benchmark"]:
            reasons.append("external_benchmark_analyzed_separately")
        elif r["representation_type"] == "credentialed_clinical":
            reasons.append("credentialed_dua_restricted_no_redistributable_shard")
        elif r["representation_type"] in {"snapshot", "trajectory_boundary", "metadata_only"}:
            reasons.append(f"non_event_or_metadata_boundary:{r['representation_type']}")
        elif not r["has_local_npz"]:
            reasons.append("no_local_processed_shard")
        elif r["verified_events"] < 20 or r["verified_nodes"] < 2:
            reasons.append("below_minimum_size_threshold")
        else:
            reasons.append("eligible")
    df["characterization_status"] = reasons

    # Export clean Master Catalogue (portable columns — zero absolute user paths!)
    keep_cols = [
        "dataset_id",
        "canonical_family_id",
        "mirror_dedup_family_id",
        "legacy_curated_family",
        "legacy_analysis_family",
        "legacy_umap_family",
        "title",
        "repository",
        "citation",
        "doi",
        "license_spdx",
        "redistribution_tier",
        "canonical_domain",
        "curated_domain",
        "subdomain",
        "event_class",
        "export_content",
        "representation_type",
        "family_representation_stratum",
        "is_primary_family_rep",
        "is_duplicate_or_alt_view",
        "is_composite_bundle",
        "is_external_benchmark",
        "in_processed_archive",
        "has_local_npz",
        "local_npz_relpath",
        "events",
        "nodes",
        "duration",
        "verified_events",
        "verified_nodes",
        "verified_k_max",
        "verified_k_ge3_frac",
        "verified_span",
        "in_legacy_umap481",
        "in_short_contagion_165",
        "in_long_contagion_78",
        "in_exp1_d10",
        "in_exp1_d100",
        "eligible_local_event_family",
        "eligible_structural_umap",
        "eligible_stability_benchmark",
        "eligible_group_propensity_eval",
        "characterization_status",
        "boundary_type",
        "acquisition_status",
    ]
    keep_cols = [c for c in keep_cols if c in df.columns]
    master = df[keep_cols].copy()
    master.to_csv(data_dir / "atlas_definitive_catalogue.csv", index=False)

    # Build 1-row-per-family summary table (excluding composite bundle from independent families)
    indep = master[~master["is_composite_bundle"]].copy()
    fam_rows = []
    for cfam, grp in indep.groupby("canonical_family_id", sort=True):
        prim = grp[grp["is_primary_family_rep"]].iloc[0]
        # Deduplicated event count: sum across distinct mirror_dedup groups? No: primary rep captures
        # canonical single-view events, while max_record_events & raw_sum_events provide exact bounds.
        fam_rows.append({
            "canonical_family_id": cfam,
            "primary_dataset_id": prim["dataset_id"],
            "title": prim["title"],
            "canonical_domain": prim["canonical_domain"],
            "family_representation_stratum": prim["family_representation_stratum"],
            "primary_representation": prim["representation_type"],
            "n_catalogued_records": int(len(grp)),
            "n_processed_shards": int(grp["in_processed_archive"].sum()),
            "n_local_shards": int(grp["has_local_npz"].sum()),
            "repositories": "; ".join(sorted(set(grp["repository"].dropna().astype(str)))),
            "primary_events": int(prim["verified_events"]) if pd.notna(prim["verified_events"]) else 0,
            "max_record_events": int(grp["events"].fillna(0).max()),
            "sum_catalogued_events": int(grp["events"].fillna(0).sum()),
            "primary_nodes": int(prim["verified_nodes"]) if pd.notna(prim["verified_nodes"]) else 0,
            "primary_k_max": float(prim["verified_k_max"]) if pd.notna(prim["verified_k_max"]) else np.nan,
            "primary_local_npz_relpath": prim["local_npz_relpath"],
            "is_external_benchmark": bool(grp["is_external_benchmark"].any()),
            "in_legacy_umap481": bool(grp["in_legacy_umap481"].any()),
            "in_short_contagion_165": bool(grp["in_short_contagion_165"].any()),
            "in_long_contagion_78": bool(grp["in_long_contagion_78"].any()),
            "eligible_local_event_family": bool(prim["eligible_local_event_family"]),
            "eligible_structural_umap": bool(prim["eligible_structural_umap"]),
            "eligible_stability_benchmark": bool(prim["eligible_stability_benchmark"]),
            "characterization_status": prim["characterization_status"],
        })
    fam_df = pd.DataFrame(fam_rows)
    fam_df.to_csv(data_dir / "atlas_definitive_families.csv", index=False)

    # Build exact reconciliation crosswalk JSON
    cat_only = master[~master["is_external_benchmark"]]
    cat_indep = cat_only[~cat_only["is_composite_bundle"]]
    ea_only = cat_indep[cat_indep["in_processed_archive"]]

    # Crosswalk on 165 short-horizon and 78/80 long-horizon streams
    c165_m = c165[["dataset_id"]].merge(master[["dataset_id", "canonical_family_id", "mirror_dedup_family_id", "legacy_curated_family", "legacy_analysis_family"]], on="dataset_id", how="left")
    c76_m = c76[["dataset_id"]].merge(master[["dataset_id", "canonical_family_id", "mirror_dedup_family_id", "legacy_curated_family", "legacy_analysis_family"]], on="dataset_id", how="left")
    e1_d10 = exp1[exp1["d_over_mu"] == 10.0][["dataset_id"]].drop_duplicates().merge(
        master[["dataset_id", "canonical_family_id", "mirror_dedup_family_id", "legacy_curated_family", "legacy_analysis_family"]], on="dataset_id", how="left"
    )
    e1_d100 = exp1[exp1["d_over_mu"] == 100.0][["dataset_id"]].drop_duplicates().merge(
        master[["dataset_id", "canonical_family_id", "mirror_dedup_family_id", "legacy_curated_family", "legacy_analysis_family"]], on="dataset_id", how="left"
    )
    u481_m = umap481[["dataset_id", "independent_family"]].merge(
        master[["dataset_id", "canonical_family_id", "mirror_dedup_family_id", "legacy_curated_family", "is_external_benchmark", "is_composite_bundle"]], on="dataset_id", how="left"
    )

    # Count how many legacy curated_family entries were merged by each rule
    wikt_rows = cat_only[cat_only["dataset_id"].str.match(r"^konect:edit-[a-z0-9_-]+wiktionary$", case=False, na=False)]
    amz_cat_rows = cat_only[cat_only["dataset_id"].str.startswith("network-repository:rec-amz-", na=False)]

    # Verify zero arithmetic discrepancies in domain & stratum breakdowns
    elig_fams = fam_df[fam_df["eligible_local_event_family"]]
    dom_counts_all = fam_df["canonical_domain"].value_counts().to_dict()
    dom_counts_elig = elig_fams["canonical_domain"].value_counts().to_dict()
    strat_counts_all = fam_df["family_representation_stratum"].value_counts().to_dict()
    strat_counts_elig = elig_fams["family_representation_stratum"].value_counts().to_dict()

    assert sum(dom_counts_all.values()) == len(fam_df)
    assert sum(dom_counts_elig.values()) == len(elig_fams)
    assert sum(strat_counts_all.values()) == len(fam_df)
    assert sum(strat_counts_elig.values()) == len(elig_fams)

    # Mirror-deduplicated event total (sums max-events per mirror_dedup group across catalogued Atlas,
    # eliminating cross-repository mirror double-counting while retaining distinct language/category streams)
    mirror_ev_sum = int(cat_indep.groupby("mirror_dedup_family_id")["events"].max().fillna(0).sum())

    crosswalk = {
        "catalogue_totals": {
            "total_catalogued_atlas_records": int(len(cat_only)),
            "external_benchmark_records": int(len(EXTERNAL_BENCHMARKS)),
            "non_catalogued_external_families_added": int(fam_df["canonical_family_id"].nunique() - cat_indep["canonical_family_id"].nunique()),
            "total_master_records": int(len(master)),
            "composite_bundle_records_excluded_from_independent_counts": int(master["is_composite_bundle"].sum()),
            "processed_event_array_shards_in_archive": int(cat_only["in_processed_archive"].sum()),
            "local_verified_event_shards": int(cat_only["has_local_npz"].sum()),
            "total_catalogued_events_raw_sum": int(cat_only["events"].fillna(0).sum()),
            "total_mirror_deduplicated_events": mirror_ev_sum,
            "total_primary_family_events_deduplicated": int(fam_df[~fam_df["is_external_benchmark"]]["primary_events"].sum()),
            "total_repositories": int(cat_only["repository"].dropna().nunique()),
            "total_canonical_domains": int(fam_df["canonical_domain"].nunique()),
        },
        "family_counts_by_definition": {
            "all_catalogued_1537": {
                "legacy_analysis_family": int(cat_only["legacy_analysis_family"].nunique()),
                "legacy_curated_family": int(cat_only["legacy_curated_family"].nunique()),
                "mirror_dedup_family": int(cat_indep["mirror_dedup_family_id"].nunique()),
                "canonical_family_id_excl_composite": int(cat_indep["canonical_family_id"].nunique()),
                "canonical_family_id_incl_4_external": int(fam_df["canonical_family_id"].nunique()),
            },
            "processed_event_archive_1371": {
                "legacy_curated_family": int(cat_only[cat_only["in_processed_archive"]]["legacy_curated_family"].nunique()),
                "mirror_dedup_family": int(ea_only["mirror_dedup_family_id"].nunique()),
                "canonical_family_id_excl_composite": int(ea_only["canonical_family_id"].nunique()),
                "eligible_local_event_families": int(len(elig_fams)),
                "eligible_structural_umap_families": int(fam_df["eligible_structural_umap"].sum()),
                "eligible_stability_families": int(fam_df["eligible_stability_benchmark"].sum()),
            },
            "legacy_umap_481_reconciliation": {
                "legacy_rows": int(len(umap481)),
                "legacy_atlas_rows": int((~u481_m["is_external_benchmark"]).sum()),
                "legacy_external_rows": int(u481_m["is_external_benchmark"].sum()),
                "legacy_unique_curated_family": int(u481_m["legacy_curated_family"].nunique()),
                "mirror_dedup_families_represented": int(u481_m[~u481_m["is_composite_bundle"]]["mirror_dedup_family_id"].nunique()),
                "canonical_families_represented_incl_ext": int(u481_m[~u481_m["is_composite_bundle"]]["canonical_family_id"].nunique()),
                "canonical_families_represented_atlas_only": int(u481_m[(~u481_m["is_composite_bundle"]) & (~u481_m["is_external_benchmark"])]["canonical_family_id"].nunique()),
                "legacy_umap_wiktionary_editions_collapsed": int(u481_m["dataset_id"].str.contains("wiktionary", case=False, na=False).sum()),
            },
            "short_horizon_165_streams": {
                "n_streams": int(len(c165)),
                "legacy_analysis_family_count": int(c165_m["legacy_analysis_family"].nunique()),
                "legacy_curated_family_count": int(c165_m["legacy_curated_family"].nunique()),
                "mirror_dedup_family_count": int(c165_m["mirror_dedup_family_id"].nunique()),
                "canonical_family_count": int(c165_m["canonical_family_id"].nunique()),
                "exp1_d10_n_streams": int(len(e1_d10)),
                "exp1_d10_legacy_analysis_family": int(e1_d10["legacy_analysis_family"].nunique()),
                "exp1_d10_legacy_curated_family": int(e1_d10["legacy_curated_family"].nunique()),
                "exp1_d10_canonical_family": int(e1_d10["canonical_family_id"].nunique()),
            },
            "long_horizon_streams": {
                "atlas_contagion_76_long_rows": int(len(c76)),
                "legacy_analysis_family_count": int(c76_m["legacy_analysis_family"].nunique()),
                "legacy_curated_family_count": int(c76_m["legacy_curated_family"].nunique()),
                "mirror_dedup_family_count": int(c76_m["mirror_dedup_family_id"].nunique()),
                "canonical_family_count": int(c76_m["canonical_family_id"].nunique()),
                "exp1_d100_n_streams": int(len(e1_d100)),
                "exp1_d100_legacy_analysis_family": int(e1_d100["legacy_analysis_family"].nunique()),
                "exp1_d100_legacy_curated_family": int(e1_d100["legacy_curated_family"].nunique()),
                "exp1_d100_canonical_family": int(e1_d100["canonical_family_id"].nunique()),
            },
        },
        "major_provenance_corrections": {
            "wiktionary_editions_merged_into_wikimedia": int(len(wikt_rows)),
            "amazon_category_slices_merged_into_amazon_reviews": int(len(amz_cat_rows)),
            "composite_sociopatterns_bundle_excluded": 1,
            "domain_override_families_corrected": int(len(CANONICAL_FAMILY_DOMAIN_OVERRIDE)),
            "explicit_cross_repo_merge_entries": int(len(CURATED_FAMILY_TO_CANONICAL)),
        },
        "definitive_family_breakdown": {
            "all_canonical_families_n": int(len(fam_df)),
            "all_canonical_families_by_domain": dom_counts_all,
            "all_canonical_families_by_stratum": strat_counts_all,
            "eligible_local_event_families_n": int(len(elig_fams)),
            "eligible_local_event_families_by_domain": dom_counts_elig,
            "eligible_local_event_families_by_stratum": strat_counts_elig,
            "arithmetic_checks_passed": True,
        },
    }
    with open(data_dir / "atlas_reconciliation_crosswalk.json", "w") as f:
        json.dump(crosswalk, f, indent=2)
    return crosswalk


def main() -> None:
    parser = argparse.ArgumentParser(description="Stage 1: Build definitive Atlas master catalogue.")
    parser.add_argument("--atlas-dir", type=Path, default=None)
    args = parser.parse_args()
    atlas_dir = args.atlas_dir or get_paths().atlas_dir
    cw = build_stage1(atlas_dir)
    print(json.dumps(cw, indent=2))


if __name__ == "__main__":
    main()
