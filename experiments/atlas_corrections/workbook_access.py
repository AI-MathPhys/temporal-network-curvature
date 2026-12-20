from integrate import P, S, read, pd
doc=P/'docs/atlas_v1.3'
cov=read('EVENT_COVERAGE',doc).set_index('record_id')
aud=read('REDISTRIBUTION_AUDIT',doc).set_index('record_id')
dictionary=read('data_dictionary',S)
for name,base in [('complete_catalogue','02_Complete_Catalogue'),('licences_and_permissions','06_Licences_and_Permissions')]:
 frame=read(name,S)
 assert frame.record_id.is_unique
 keys=frame.record_id
 for col,value,desc,unit in [
 ('v13_access',keys.map(cov.access),'Availability of this record in the corrected release. A verified equivalent reuses a different record.','Text'),
 ('v13_archive',keys.map(cov.archive),'Archive or guide. Consult EVENT_COVERAGE.csv for the exact member and any alias.','Text'),
 ('v13_deposited_events',keys.map(cov.deposited_elapsed_contribution),'Nonredundant elapsed-time events represented by downloadable rows or verified equivalents.','Integer'),
 ('v13_provider_events',keys.map(cov.provider_elapsed_contribution),'Nonredundant elapsed-time events requiring provider access.','Integer'),
 ('v13_projection_terms',keys.map(cov.applicable_terms),'Terms for the specified representation. These do not grant redistribution rights over full provider inputs.','Text'),
 ('v13_action',keys.map(aud.action),'Distribution decision and conditions for records covered by the 310-record audit. For other records see release credits.','Text')]:
  if name=='complete_catalogue' and col in ['v13_projection_terms','v13_action']:continue
  frame[col]=value
  if col not in dictionary.loc[dictionary.sheet_name==base,'column_name'].values:
   add=dict(sheet_name=base,column_name=col,definition=desc,data_type=unit,measurement_unit='Events' if unit=='Integer' else 'Label or key',allowed_values='Count' if unit=='Integer' else 'Text',missing='Unavailable or inapplicable',mathematical_definition='',section='Release v1.3')
   last=dictionary.index[dictionary.sheet_name==base].max()+1
   dictionary=pd.concat([dictionary.iloc[:last],pd.DataFrame([add]),dictionary.iloc[last:]],ignore_index=True)
 if name=='licences_and_permissions':
  for k,row in aud.iterrows():
   mask=keys==k
   frame.loc[mask,'distribution_decision']={'included':'Projection included','verified_alias':'Verified equivalent','provider_only':'Provider access'}[row.disposition]
   frame.loc[mask,'distribution_decision_rationale']=row.reason
 assert frame.v13_deposited_events.sum()==2577453259
 frame.to_csv(S/(name+'.csv'),index=False,lineterminator='\n')
dictionary.loc[dictionary.column_name=='included_in_public_event_bundle','definition']='Original base-bundle status. See v13_access and v13_archive for the corrected release.'
dictionary.loc[dictionary.column_name=='release_bundle','definition']='Original release bundle. See v13_archive for current release files.'
dictionary.loc[dictionary.column_name=='reviewed_events','definition']='Reviewed event count for the analyzed representation. Mangal excludes the undated observations.'
dictionary.loc[dictionary.column_name=='reviewed_nodes','definition']='Node count after corrections. Mangal counts the taxa observed in dated interactions.'
dictionary.loc[dictionary.column_name=='event_contribution','definition']='Contribution to the corrected nonredundant elapsed-time total after exclusions, mirrors and date checks.'
dictionary.to_csv(S/'data_dictionary.csv',index=False,lineterminator='\n')
print('ready')
