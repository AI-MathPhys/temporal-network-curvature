"""Scientific labels are keyed to the exact, machine-readable table headers."""
import pandas as pd
import re
spec="""archive_id Stable identifier for a repository label. A marks a resource archive and X an external source.
archive_name Source label retained from the catalogue. Several labels can refer to one platform.
scope Resource denotes the v1 inventory. External denotes a separately analysed corpus.
record_count Number of master records assigned to the label.
domains Harmonized scientific domains represented by these entries.
coverage Source subdomains represented in this collection.
host Hosting organization identified from the provider or the deposit.
archive_url Portal or common provider home page. Use the record links for individual deposits.
example_source One source page within this collection, for orientation.
example_title Title of the example record.
associated_publication Reference attached to a single deposit with a publication DOI.
publication_doi DOI link to an associated article, where distinguished from a data deposit.
dataset_doi DOI link to the source dataset, where identified.
recommended_citation Source reference or direction to the specific record. Check contributor instructions before citing.
archive_terms Scope of available archive guidance. Individual grants take precedence.
archive_terms_url Archive policy or catalogue of dataset-specific terms.
access_status Access conditions documented here. Unverified means that the access route needs checking.
dataset_terms Whether distinct grants were found. A single observed grant does not establish uniform coverage.
event_bundle_records Number of records located in the six public event archives.
record_id Catalogue key. In a family eligibility row it identifies the chosen primary record.
title Dataset name or title of the family representative.
family_id Canonical study or platform key. The composite has no analytical family.
domain Harmonized scientific domain of the family.
description Source description, with the title used if no independent scientific description was available.
citation Original catalogue citation. A repository listing may lack a journal article.
citation_status Provenance of the citation. A repository record is a listing.
source_page Original retrieval page or related project landing page for external benchmarks.
study_url Study reference recorded by the source catalogue. May equal the retrieval page.
source_doi DOI supplied by the catalogue, without inferring whether it identifies data or an article.
node_definition Entity represented by a node when supported by the source description.
event_definition Meaning or recorded temporal representation of an interaction.
group_status What the source reports about event membership, grouping or projection.
representation_type Availability and representation class in the harmonized inventory.
directed Direction indicator supplied by the harmonized catalogue.
bipartite Whether the recorded network distinguishes two sets of participants.
attributes Documented interpretation of a weight or other event attribute.
weight_mean Mean recorded event weight in the source convention.
nodes Catalogue node count before block sampling.
events Number of events reported in the source inventory, before deduplication.
duration Catalogue time span in the recorded time unit.
time_unit Source clock unit or origin. Native units and indices are not converted to seconds.
temporal_resolution Recorded timestamp increment, where documented. Distinct from a fitted waiting time.
timestamp_status Source assessment of the meaning or availability of time labels.
group_order_mean Mean recorded number of participants per event.
verified_k_max Largest observed event cardinality in the verified stream.
verified_k_ge3_frac Fraction of verified events with three or more participants.
mirror_id Key grouping mirrors and redundant views before overlap deductions.
provenance_label Original grouping key, retained even for the composite outside the family table.
is_composite_bundle Whether this record combines streams listed elsewhere.
label_representative Chosen representative within the source label, including the excluded composite singleton.
mirror_maximum Selected resource record with the largest event count in a mirror group. Record ID breaks ties.
in_event_inventory Whether the record contributes a positive number of events to the strict inventory.
event_contribution Events retained after removing composites, alternate views and overlapping slices. Family rows sum retained records.
accounting_reason Why the record contributes events or is excluded. A missing source count contributes zero.
in_processed_archive Event array listed in the processed inventory, regardless of release permissions.
array_available Local event data present at analysis time. This does not imply public access.
license_id Unique key for the record-specific rights review.
declared_terms Historical release label. Some labels are exclusion categories rather than legal grants.
license_name Grant identified at the original provider, where sufficiently documented.
raw_data_redistribution Screening result for sharing the source data in their original form.
harmonized_data_redistribution Screening result for sharing converted events under the identified grant.
derived_statistics_redistribution Clearance for publishing derived quantities. Unclear pending a use-specific assessment.
included_in_public_event_bundle Record appears in a published Zenodo event ZIP, regardless of current review status.
release_bundle Short name of the event archive on Zenodo. Empty for unbundled records.
interaction_order Observed arity or a documented pairwise representation. Mixed means both smaller and higher orders.
primary_dataset_id Chosen record for canonical family analysis.
primary_representation Representation of the chosen record.
n_catalogued_records Catalogue entries associated with the family, before mirror collapse.
n_processed_shards Number of processed arrays listed for the family.
n_local_shards Number of locally available constituent arrays before mirror collapse.
repositories Source collections represented in this family.
is_external_benchmark Whether the family is a separate benchmark outside the resource inventory.
mirror_units Number of distinct mirror groups, including groups with no processed data.
available_streams Distinct mirror groups with locally available event arrays.
characterized_networks Number of observations retained for the Figure 1 geometry.
availability Availability category at analysis time. A family may be restricted, unavailable, non-event or analysed separately.
structural_eligibility Family represented among the 381 observations.
selection_rule Representation preference from native groups through dyads to archived data and metadata. Larger verified streams break ties before alphabetical IDs.
representative_reference Catalogue reference for the primary record. See each record for other citations.
license_ids List of rights keys for all constituent records. Filter the catalogue by family for the reverse lookup.
licensing Summary of observed grants. Mixed includes combinations of identified and unresolved terms.
marginal_fit Lowest-AIC law for pooled positive gaps in the primary record, including records outside the geometry.
clock_record Record used for the individual clock analysis of a family.
clock_status Outcome of entity fitting. A load failure differs from a lack of eligible entities.
n_fitted_entities Entities fitted by maximum likelihood with at least 20 positive gaps. Up to 500 per family.
kappa_node_mle_median Median of individual maximum-likelihood Weibull shapes for the clock record.
kappa_node_mle_q25 Lower quartile of individual maximum-likelihood Weibull shapes.
kappa_node_mle_q75 Upper quartile of individual maximum-likelihood Weibull shapes.
kappa_node_logstd_median Median individual shape estimated from dispersion of log gaps in the clock analysis.
kappa_pooled_raw_mle Maximum-likelihood shape from pooled unnormalized gaps.
resolved_scales Distinct time scales with a finite contrast and at least 20 scored events.
coarsening Family has a resolved native contrast and at least one resolved coarser scale.
network_id Mirror key of the distinct observation used in Figure 1. Join to its selected record via record_id.
verified_nodes Nodes in the verified stream before block sampling.
verified_events Events in the verified stream before block sampling.
verified_span Verified elapsed time from first to last event, where recorded.
native_representation Native higher order if more than 1% of events have at least three participants, otherwise native dyadic.
descriptor_nodes Nodes in the contiguous descriptor block.
descriptor_events Events in the contiguous descriptor block.
descriptor_duration Elapsed time in the descriptor block.
mu Mean positive gap between successive events of the same node.
block_events Event count in the spreading eligibility block.
block_nodes Node count in the spreading eligibility block.
block_mu Mean positive node gap in the spreading eligibility block. Sets the horizon scale.
block_mean_arity Mean number of participants per event in the eligibility block.
block_distinct_timestamps Number of distinct time labels in the eligibility block.
F1_simultaneity Fraction of event times beyond the first occurrence of each timestamp.~1 − distinct timestamps / events
F2_iet_burstiness Burstiness of pooled positive node gaps with mean m and standard deviation s.~(s − m) / (s + m)
F3_weibull_kappa Median log-gap dispersion estimate across nodes with ≥12 gaps. Distinct from fitted individual clocks.~median clip[π / (√6 SD(ln gap)), 0.12, 5]
F4_iet_cv Log-transformed coefficient of variation of pooled positive gaps.~ln(1 + SD(gap) / mean(gap))
F5_lag1_autocorr Median node-level Spearman correlation between consecutive positive gaps.~median ρ(gapᵢ, gapᵢ₊₁)
F6_renewal_defect Median two-sample Kolmogorov–Smirnov distance between next-gap distributions split at the median previous gap.~median sup |CDF(short) − CDF(long)|
F7_partner_switch Fraction of consecutive dyadic contacts that change partner, using up to 80 active nodes, the first 50,000 events and ≥20 transitions.~changes / transitions
F8_window_union_log_k Log mean size of the participant union within recorded time bins with at least two participants.~ln(mean union size)
I1_macro_modulation Variation of event counts across ten equal-duration bins.~ln(1 + CV(bin counts))
I2_participation_entropy Normalized entropy of node incidence shares p among N active nodes.~−Σ p ln(p) / ln(N)
I3_active_core_ratio Normalized log effective core size based on squared node shares.~−ln(Σ p²) / ln(N)
I4_hub_dominance Largest incidence count relative to mean activity, on a log scale.~ln(1 + N max(p))
I5_tie_recurrence Fraction of events repeating a previously seen dyad or group.~1 − distinct groups / events
I6_neighborhood_breadth Typical effective partner count d relative to other active nodes. For partner shares q, d = 1 / Σ q². Projection uses orders 2–25.~ln(1 + median(d) / (N − 1))
I7_partner_heterogeneity Variation in effective partner counts defined for I6.~ln(1 + CV(d))
I8_native_log_arity Log mean cardinality of native events.~ln(mean group size)
I9_native_order_entropy Entropy of native event cardinalities with frequencies P(k).~−Σ P(k) ln P(k)
best_iet_fit Minimum-AIC distribution of pooled positive gaps in the network block. Insufficient data means no fit.
umap_x First coordinate in the descriptive structural embedding. No physical units.
umap_y Second coordinate in the descriptive structural embedding. Orientation is arbitrary.
region_k9 Descriptive consensus region in the nine-region partition. Labels are unordered.
region_k8 Alternative descriptive partition into eight regions.
is_cohort_canonical_rep Selected structural representative among observations of the family.
sweep_type Predetermined support budget used for the expanded propensity estimate.
event_budget Event limit for the selected propensity comparison.
max_candidates Maximum number of competing groups considered.
candidate_coverage Fraction of held-out events covered by eligible candidates.
events_scored Held-out events scored in the expanded propensity analysis.
timestamps_scored Distinct scored held-out timestamps.
degk_tb_mean Degree-matched log-likelihood contrast averaged by timestamp. Positive values favour multiplicative propensity.~mean by timestamp of log P(product) − log P(arithmetic mean)
degk_classification Direction of evidence for the scored contrast. Filter on qualification before inference.
primary_propensity Candidate coverage ≥0.5%, ≥50 events and ≥20 scored timestamps.
strict_propensity Candidate coverage ≥2%, ≥100 events and ≥50 scored timestamps.
spreading All primary strict-time spreading methods completed at D = 10μ and p = 0.2.
multiplicity Matched source windows evaluated in the interaction rank analysis at D = 10μ.
four_horizons At least four evaluated horizons at p = 0.2.
eight_horizons All eight horizons evaluated at p = 0.2.
robustness Included in observation robustness. Downstream support varies by operator.
unit Statistical unit of the row. Filter before counting.
structural Included in the geometry at the stated statistical unit.
network_gap_fit Pooled positive-gap fit available for the observation.
propensity_status Qualification level or reason why no contrast could be scored.
rank_status Completion or ineligibility of the 10μ rank spectrum.
rank_reason Source support or representation check for multiplicity.
spreading_status Evaluation outcome. Computationally unresolved streams passed preliminary eligibility.
spreading_reason Execution or support reason, including timeouts and pair-operation limits.
horizon_status Outcome for the trajectory with four or more evaluated horizons.
horizon_reason Limitation recorded during horizon evaluation.
horizons_evaluated Number of completed distinct horizons, including partial ladders.
evaluated_multiples Evaluated horizon durations expressed as multiples of the block mean gap.
robustness_reason Sample or event representation limitation for observation perturbations.
generalization_group Prior benchmark membership by observation and canonical family.
generalization_test Completed spreading evaluation in a previously unevaluated canonical family.
structural_reason Geometry inclusion or reason for family exclusion.
marginal_waiting Positive-gap law selected on the primary family record.
individual_clock At least one qualifying individual clock fitted in the family comparison.
fit_status Marginal gap law or support limitation for this family.
coarsening_reason Availability of qualifying native and coarse scales.
release_label Original v1 rights or exclusion label. Never treat it alone as permission.
spdx_identifier Standard short identifier when the applicable version was identified.
license_version Version number established from the provider.
license_url Link to the identified legal instrument or dedication.
terms_of_use_url Provider terms or the deposit where reuse conditions are declared.
rights_holder Party explicitly documented as holding rights. Authors and hosts are not assumed to own rights.
license_scope Material addressed by the evidence. Software, metadata, documentation and outputs require separate review.
registration_required Account registration condition. Unclear means not established.
data_use_agreement_required Whether a separate agreement is documented.
institutional_approval_required Institutional authorization condition where established.
original_access_url Entry point to request or retrieve data directly from the source.
modification_permitted Whether the documented grant allows changes to covered material.
commercial_use_permitted Whether commercial use of covered material is authorized.
attribution_required Attribution obligation under the identified terms, distinct from scholarly citation.
share_alike_required Whether a reciprocal licence obligation may apply to covered adaptations.
additional_restrictions Access, scope or reuse limits requiring further attention.
required_attribution Credit direction for the applicable grant. Consult the original entry for names.
required_license_notice Notice to retain if redistributing covered material.
required_disclaimer Source disclaimers to carry forward when applicable.
modification_notice_required Whether a notice of changes may be required.
redistribution_conditions Conditions to check before releasing events or adaptations.
license_evidence_url Specific declaration, agreement, DOI metadata or provider policy checked.
license_evidence_excerpt Short normalized licence designation from the source, where identified.
verification_date Date of provider evidence review, including unresolved checks.
verification_status Verified identifies an explicit declaration. Policy only lacks data-specific scope. Version unresolved requires a version match. Unresolved lacks a verified grant.
verification_notes Scope limitations, differences or reason to seek additional evidence.
conflicting_license_information Whether identified terms differ from the historical label. Unclear includes insufficient evidence.
included_in_public_metadata Present in the Zenodo v1 public catalogue.
included_in_public_derived_statistics A derived feature event count is recorded in the public v1 catalogue. Other analyses are separate.
retrieval_instructions_provided A source or project page is supplied for follow-up. An exact extract may require contacting the authors.
distribution_decision Review priority for public reuse. No new event data accompany this workbook.
distribution_decision_rationale Evidence behind the recommendation, independent of actual previous distribution.
sheet_name Worksheet to which this variable belongs.
column_name Exact column heading.
definition Scientific meaning of the field.
data_type Stored value type in the scientific tables.
measurement_unit Unit or scale of the recorded value.
allowed_values Observed codes or admissible value class. Categories reflect this release.
missing Meaning of a blank field.
mathematical_definition Calculation or transformation, where applicable.
section Relevant manuscript section or resource documentation.
topic Subject of the overview row.
detail Interpretation, source location or instructions for the reader."""
definitions=dict(line.split(' ',1) for line in spec.splitlines())
def dictionary(names,tables):
    entries=[]
    for i,df in enumerate([pd.DataFrame(columns=['topic','detail']),*tables,pd.DataFrame(columns='sheet_name column_name definition data_type measurement_unit allowed_values missing mathematical_definition section'.split())]):
        for key in df:
            a=df[key].dropna()
            weight=key.endswith('_weight')
            if weight:
                info='Share of one family for '+key[:-7].replace('_',' ')+'. Only eligible observations receive weight.~1 / number of eligible observations in this family'
            else:info=definitions[key]
            label,_,math=info.partition('~')
            values=set(map(str,a))
            numeric=pd.api.types.is_numeric_dtype(a)
            typ='Flag' if values and values<={'True','False'} else ('Integer' if numeric and all(float(z).is_integer() for z in a) else ('Number' if numeric else 'Text'))
            unit='Not applicable'
            if typ in ['Integer','Number']:
                unit='Count' if typ=='Integer' else 'Dimensionless'
                if key in ['mu','duration','temporal_resolution','descriptor_duration','verified_span','block_mu']:unit='Record time unit'
                if key in ['region_k9','region_k8']:unit='Label'
                if key=='weight_mean':unit='Source units'
                if key=='degk_tb_mean':unit='Log likelihood contrast'
                if key in ['umap_x','umap_y']:unit='Embedding units'
            allowed='Text or identifier'
            if values and len(values)<=12 and sum(map(len,values))<230 and typ in ['Text','Flag']:allowed=' | '.join(sorted(values))
            if typ in ['Integer','Number']:allowed='0 to 1' if weight or key in ['candidate_coverage','verified_k_ge3_frac'] else ('Nonnegative integer' if typ=='Integer' else 'Finite number')
            if key.endswith(('_doi','_url')) or key in ['source_page','example_source']:allowed='HTTP or HTTPS link'
            if key=='verification_date':allowed='ISO date'
            missing='Outside this unit or unavailable' if i==5 else 'Unreported or not applicable'
            if i==6:missing='Not established or outside scope. No permission implied.'
            if weight:missing='Outside eligible cohort'
            if i==4 and key.startswith(('kappa','n_fitted')):missing='No fitted clock on this record. See family row.'
            if info.startswith('Median') or re.match(r'^[FI]\d_',key):missing='Insufficient support or undefined estimate'
            ref=['Methods','B1','B1','B1–B3','B2–B4','B1–B4','Data availability','Resource guide'][i]
            if 'propensity' in key or key.startswith('degk'):ref='B2 and F2'
            entries.append(dict(sheet_name=names[i],column_name=key,definition=label,data_type=typ,measurement_unit=unit,allowed_values=allowed,missing=missing,mathematical_definition=math,section=ref))
    return pd.DataFrame(entries)
