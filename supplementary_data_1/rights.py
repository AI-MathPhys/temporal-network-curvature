"""Dated, record-specific decisions. No permission follows from a repository name alone."""
import re
from pathlib import Path

DAY = '2026-12-19'
CC = 'https://creativecommons.org/'
URLS = {'CC0-1.0': CC+'publicdomain/zero/1.0/', 'CC-BY-4.0': CC+'licenses/by/4.0/',
        'CC-BY-SA-4.0': CC+'licenses/by-sa/4.0/', 'CC-BY-NC-SA-3.0': CC+'licenses/by-nc-sa/3.0/',
        'ODbL-1.0':'https://opendatacommons.org/licenses/odbl/1-0/',
        'PDDL-1.0':'https://opendatacommons.org/licenses/pddl/1-0/'}
CC0, BY, SA, NC, ODB, PDDL = URLS
TERMS = {
    'Open University':(BY,'https://archive.ics.uci.edu/dataset/349/open+university+learning+analytics+dataset'),
    'UCI Machine Learning Repository':(BY,'https://archive.ics.uci.edu/dataset/502/online+retail+ii'),
    'LANL Cyber':(CC0,'https://csr.lanl.gov/data/cyber1/'),
    '4TU quantum network experiments':(BY,'https://api.datacite.org/dois/10.4121/16912522'),
    'GBIF / NEON Biorepository':(BY,'https://api.gbif.org/v1/dataset/12315bb8-8ab3-446a-b5a4-2be93aade242'),
    'ANEEL Open Data':(ODB,'https://dadosabertos.aneel.gov.br/api/3/action/package_show?id=ocorrencias-emergenciais-nas-redes-de-distribuicao'),
    'DataSF / San Francisco Fire Department':(PDDL,'https://data.sfgov.org/api/views/nuek-vuh3.json'),
    'UCDP conflict events':(BY,'https://ucdp.uu.se/downloads/'),
    'Gravitational-wave observatories':(BY,'https://gwosc.org/data/')}
ZEN = dict.fromkeys('8430332 13365584 14228751 16811928 18334093 21320892 20204946 17547955 17855209 12581515'.split(),BY)
ZEN.update({'4744654':CC0,'10488964':SA})
ZERO = set('south-african-households-contact-matrices south-african-households-contact-networks co-location-data-for-several-sociopatterns-data-sets sfhh-conference-data-set test contacts-in-a-workplace kenyan-households-contact-network'.split())
SOC = dict(zip('south-african-households-contact-matrices contact-patterns-in-a-village-in-rural-malawi baboons-interactions co-location-data-for-several-sociopatterns-data-sets sfhh-conference-data-set test kenyan-households-contact-network primary-school-temporal-network-data high-school-contact-and-friendship-networks high-school-dynamic-contact-networks hospital-ward-dynamic-contact-network primary-school-cumulative-networks'.split(),
               '10.1371/journal.pone.0296810 10.1140/epjds/s13688-021-00302-w 10.1098/rspa.2019.0737 10.1140/epjds/s13688-018-0140-1 10.1371/journal.pone.0011596 10.1140/epjds/s13688-018-0140-1 10.1140/epjds/s13688-016-0084-2 10.1186/s12879-014-0695-9 10.1371/journal.pone.0136497 10.1371/journal.pone.0107878 10.1371/journal.pone.0073970 10.1371/journal.pone.0023176'.split()))
SOC.update({'contacts-in-a-workplace':'10.1017/nws.2015.10',
            'south-african-households-contact-networks':'10.7554/eLife.84753'})
CREDITS={
 'sociopatterns:baboons-interactions':'V. Gelardi et al. (2020). Proc. R. Soc. A 476, 20190737.',
 'sociopatterns:contact-patterns-in-a-village-in-rural-malawi':'L. Ozella et al. (2021). EPJ Data Science 10, 46.',
 'sociopatterns:contacts-in-a-workplace':'M. Génois et al. (2015). Network Science 3, 326.',
 'sociopatterns:kenyan-households-contact-network':'M. C. Kiti et al. (2016). EPJ Data Science 5, 21.',
 'sociopatterns:south-african-households-contact-networks':'J. Kleynhans et al. (2023). eLife 12, e84753.',
 'github:pam2025-multi-carrier-5g':'NUWiNS and Chen et al. (2025). PAM. DOI 10.1007/978-3-031-85960-1_19.',
 'usgs:gccel-arrivals':'H. M. Benz (2021). Global Catalog of Calibrated Earthquake Locations. USGS. DOI 10.5066/P95R8K8G.',
 'ivs:vlbi-2025':'IVS 2025 observing sessions. A. Nothnagel et al. (2017). J. Geod. 91, 711–721. DOI 10.1007/s00190-016-0950-5.',
 'rescan:euppollnet':'Jose B. Lanuza, Tiffany Knight, Nerea Montes-Perez, Will Glenny and Ignasi Bartomeus. EuPPollNet v1.3.0. Zenodo. DOI 10.5281/zenodo.15183272.'
}
for slug in ['sfhh-conference-data-set','test','co-location-data-for-several-sociopatterns-data-sets']:
    CREDITS['sociopatterns:'+slug]='M. Génois and A. Barrat (2018). EPJ Data Science 7, 11.'
for slug,doi in SOC.items():
    key='sociopatterns:'+slug
    if key in CREDITS:CREDITS[key]+=' DOI '+doi+'.'
DRY = set(Path('evidence/datacite_cc0.txt').read_text().split())
UNKNOWN='Unclear'
def assess(d,h):
    src=h['source_page']
    tag=h['license_spdx']
    provider=h['repository']
    bundled=bool(h['anonymized_shard_relpath'])
    oid=d.split(':',1)[-1]
    rule=evidence=note=excerpt=''
    scope='Original data'
    status='Unresolved'
    explicit=False
    if provider in TERMS and bundled:
        rule,evidence=TERMS[provider]
    dryad=re.search(r'10\.5061/dryad\.(\w+)',src)
    if dryad and dryad[1] in 'dfn2z358r ngf1vhj2g mcvdnckd6 wwpzgmshb 3j9kd5206 xpnvx0knc wm37pvn1g qt000'.split():
        rule,evidence=CC0,'https://datadryad.org/api/v2/datasets/doi%3A10.5061%2Fdryad.'+dryad[1]
    elif h['doi'] in DRY:
        rule,evidence=CC0,'https://api.datacite.org/dois/'+h['doi']
    elif provider.startswith('Dryad') and bundled:
        evidence='https://datadryad.org/stash/terms'
        note='Dryad uses CC0 for deposited data. Confirm the specific deposit and third-party components.'
        status='Policy only'
    for number in ['24171927','26877640']:
        if number in src:
            evidence='https://api.figshare.com/v2/articles/'+number
            note='The Figshare licence fields were empty. Obtain a grant from the provider.'
    if bundled:
        for num,lic in ZEN.items():
            if num in src or h['doi']=='10.5281/zenodo.'+num or (num=='12581515' and provider=='Zenodo ORBITAAL'):
                rule,evidence=lic,'https://zenodo.org/api/records/'+num
        if provider=='NUWiNS / GitHub':
            rule=CC0
            evidence='https://github.com/NUWiNS/pam2025-multi-carrier-dataset/blob/782b712599f3710f7d3acff57097af6ca14660ae/LICENSE'
            note='The data release includes a root CC0 dedication predating the dataset. All 5,053 distinct Git LFS object hashes occur in the source inventory. Preserve separate third-party rights.'
            scope='Repository data and software to the extent controlled by the contributors'
        if tag=='USGov-PD':
            note='Check authorship and third-party components. Government hosting alone does not establish public domain status.'
    if provider=='KONECT':
        status='Policy only'
        evidence='https://www.konect.cc/about/'
        note='Project reference only. Check the source cited by each network. Software terms do not cover the data.'
        if d.startswith('konect:edit-'):
            evidence='https://dumps.wikimedia.org/legal.html'
            note='Wikimedia terms vary by content. Confirm coverage of the extracted edit history and the KONECT transformation.'
    if provider=='Network Repository':
        status='Policy only'
        evidence='https://networkrepository.com/policy.php'
        note='The archive specifies CC BY-SA. Confirm upstream rights and dataset-specific credit before sharing.'
        excerpt='CC BY-SA'
        scope='Repository database'
    if d.startswith('noaa:goes-glm:') and 'glm-level-2' in src:
        rule,evidence=CC0,src
        note='The Level 2 catalogue explicitly lists CC0. The earlier label refers to government works. Both are in the public-domain bundle.'
    if tag=='USGov-PD' and not rule:
        if d=='usgs:gccel-arrivals':
            rule=CC0
            evidence='https://www.usgs.gov/data/global-catalog-calibrated-earthquake-locations'
            note='USGS identifies DOI 10.5066/P95R8K8G as CC0. Use this declaration for the deposit. The historical extraction was not reconstructed.'
        if d=='ivs:vlbi-2025':
            evidence='https://ivscc.gsfc.nasa.gov/about/org/documents/ivsTOR.html'
            note='IVS permits public access. Confirm redistribution of the derived session table and remove the unsupported blanket US government designation.'
            status='Unresolved'
    if tag.startswith('GFW-'):
        status='Policy only'
        evidence='https://globalfishingwatch.org/faqs/can-i-use-global-fishing-watch-apis-for-commercial-purposes/'
        note='API usage terms limit commercial use. Check export-specific terms before distributing any data.'
    if d=='rescan:euppollnet':
        rule=BY
        evidence='https://zenodo.org/records/15183272'
        note='Source SHA-256 matches v1.3.0. Retain the licence and change notice, add the five dataset creators and replace the indirect reference with the version DOI.'
    if d=='google:surface-code-d29':
        evidence='https://zenodo.org/api/records/13273331'
        note='CC BY 4.0 on the related deposit. The precise extract and its mapping to the external benchmark need confirmation.'
        status='Version unresolved'
    if provider=='SocioPatterns':
        evidence=src.replace('infectious-exhibition-dynamic','infectious-sociopatterns-dynamic')
        rule=CC0 if oid in ZERO else NC
        if oid in ['baboons-interactions','contact-patterns-in-a-village-in-rural-malawi']:
            rule='CC BY-NC-SA (version unspecified)'
            note='Source checksums match. Confirm which BY-NC-SA version governs the data. Add the requested study citation and remove the unsupported academic-only restriction.'
        if oid in ZERO and bundled:
            note='Source checksums match the CC0 entry. Separate this file from the noncommercial bundle and preserve the requested study credit.'
            if oid in ['contacts-in-a-workplace','test','sfhh-conference-data-set']:
                note+=' Withhold the transformed file until timestamp and node columns have been corrected.'
    credential=d.startswith('physionet:') and 'demo' not in d
    if d.startswith('physionet:'):
        evidence=src.rstrip('/').rsplit('/',1)
        evidence=evidence[0]+'/view-license/'+evidence[1]+'/'
        if not credential:
            rule=ODB
            note='Open FHIR demo. The release groups this record with credentialed data.'
        else:
            rule='Korea Credentialed Health Data License 1.0.0' if 'inspire' in d else 'PhysioNet Credentialed Health Data License 1.5.0'
            note='Credentialed access only. Follow the data use agreement and review any aggregate release for disclosure risk.'
    if rule:
        status='Verified' if rule in URLS or credential else 'Version unresolved'
        excerpt=rule
        explicit=status=='Verified'
    conflict=bool(rule and tag and tag!='Metadata-Boundary-Only' and tag!=rule and not (credential and 'PhysioNet' in rule))
    od=rule==ODB
    public=rule in [CC0,PDDL]
    if rule in [ODB,PDDL]:scope='Database contents and structure'
    if rule=='CC BY-NC-SA (version unspecified)' or (rule==CC0 and tag=='USGov-PD'): conflict=False
    cond='Check dataset terms, third-party rights and access agreements before redistribution.'
    raw=harm=mod=commercial=attrib=sa=mod_notice=UNKNOWN
    required=notice=disclaimer=''
    if rule in URLS:
        raw=harm=mod='Permitted' if public else 'Conditional'
        commercial='Prohibited' if rule==NC else mod
        attrib='No' if public else 'Yes'
        sa='Yes' if rule in [ODB,NC,SA] else 'No'
        mod_notice='No' if public else 'Conditional'
        cond='Check rights outside the dedication, including privacy and third-party content.' if public else 'Credit authors, cite source, retain licence and indicate changes.'
        if sa=='Yes':cond+=' Apply share-alike to covered adaptations.'
        if od:cond+=' Check database access obligations and separate rights in contents.'
        if rule==NC:cond+=' Noncommercial reuse only.'
        if not public:
            required='Credit the named contributors and source as specified at the linked entry.'
            notice='Retain copyright and licence notices and link to the applicable terms.'
            disclaimer='Preserve supplied disclaimers.'
    if credential:
        raw=harm='Prohibited' if 'inspire' not in d else UNKNOWN
        cond=note
    if rule=='CC BY-NC-SA (version unspecified)':
        attrib=sa='Yes'
        commercial='Prohibited'
    if provider=='Network Repository':
        required='Cite Rossi and Ahmed (2015), Network Repository and the original data contributors.'
        notice='Retain database notices, attribution and share-alike terms.'
        attrib=sa='Yes'
    if tag.startswith('GFW-'):commercial='Conditional'
    if not note:
        note='Declaration covers the source named here. Check attribution and third-party exceptions.' if explicit else 'No dataset-specific grant verified. The original release classification is retained separately.'
    if not tag:tag='External corpus'
    access='Credentialed' if credential else ('Open' if explicit else 'Unverified')
    if tag=='GFW-API-Terms-CC-BY-NC-SA-4.0':access='API registration reported'
    action='Review' if conflict or not explicit else ('Withhold events' if credential else 'Check conditions')
    if d=='rescan:euppollnet':
        action='Review'
        required=CREDITS[d]
    if d in CREDITS and d.startswith('sociopatterns:') and not public:
        required='SocioPatterns. '+CREDITS[d]
    if bundled and action=='Review':action='Review published bundle'
    return dict(license_id=h['license_id'],record_id=d,archive_id=h['archive_id'],release_label=tag,
        license_name=rule,spdx_identifier=rule if rule in URLS else '',
        license_version=rule.split()[-1] if credential else (rule.split('-')[-1] if rule in URLS else ''),
        license_url=URLS.get(rule,evidence if credential else ''),terms_of_use_url=evidence,
        rights_holder='',license_scope=scope,access_status=access,registration_required='Yes' if credential or tag.startswith('GFW-') else ('No' if 'fhir-demo' in d else UNKNOWN),
        data_use_agreement_required='Yes' if credential else UNKNOWN,institutional_approval_required=UNKNOWN,
        original_access_url=src,raw_data_redistribution=raw,harmonized_data_redistribution=harm,
        derived_statistics_redistribution=UNKNOWN,modification_permitted=mod,commercial_use_permitted=commercial,
        attribution_required=attrib,share_alike_required=sa,additional_restrictions=note if note and not explicit or credential else '',
        required_attribution=required,recommended_citation=CREDITS.get(d,h['citation']),required_license_notice=notice,
        required_disclaimer=disclaimer,modification_notice_required=mod_notice,redistribution_conditions=cond,
        license_evidence_url=evidence,license_evidence_excerpt=excerpt,verification_date=DAY if evidence else '',
        verification_status=status,verification_notes=note,conflicting_license_information='Yes' if conflict else ('No' if explicit and tag!='Metadata-Boundary-Only' else UNKNOWN),
        included_in_public_event_bundle=bundled,included_in_public_metadata=not h['is_external_benchmark'],
        included_in_public_derived_statistics=h['has_public_metrics'],retrieval_instructions_provided=bool(src),
        distribution_decision=action,distribution_decision_rationale=note if action!='Check conditions' else cond)
