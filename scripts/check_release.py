#!/usr/bin/env python3
"""Check the source-only release and optional captured axiom output."""
import sys
sys.dont_write_bytecode=True
import argparse,hashlib,json,re
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from lean_syntax import pieces,command_tokens
ROOT=Path(__file__).resolve().parent.parent
BAD=re.compile(r'github\.com/jacopoborga/DirectedDistances(?:[/\s]|$)|(?:/(?:home|orcd|tmp)/[A-Za-z0-9_.-]+|\.lake/(?:armstrong|aws|campaign)|paper/source/[A-Za-z0-9_.-]+|docs/(?:frozen|standing|routine|paper-inventory))|-----BEGIN [A-Z ]*PRIVATE KEY-----|AKIA[0-9A-Z]{16}|gh[pousr]_[A-Za-z0-9]{20,}|sk-(?:proj-|ant-)?[A-Za-z0-9_-]{20,}')
FORBIDDEN_SUFFIXES={'.pdf','.tex','.zip','.tar','.gz','.tgz','.xz','.7z','.olean','.ilean','.pyc','.sqlite','.db','.pem'}
PROBE_SOURCES={'Axioms':'Axioms','Providers':'Providers','ConstantWindow':'ConstantWindowCheck','SourceDomains':'SourceScopeCheck','PalomarBusemann':'PalomarBusemannAxioms','PalomarFinite':'PalomarFiniteAxioms'}
# One Palomar entry per Challenge: its Solution, Comparator configuration, metadata and axiom probe.
ENTRIES={'Challenge.lean':('Solution.lean','comparator.json','formalization.yaml','PalomarBusemann'),
 'ChallengeFinite.lean':('SolutionFinite.lean','palomar/finite-maps/comparator.json','palomar/finite-maps/formalization.yaml','PalomarFinite')}
ENTRY_MODULES={x[:-5] for k,v in ENTRIES.items() for x in (k,v[0])}
AUDIT_IMPORTS={'verification/'+PROBE_SOURCES[v[3]]+'.lean':v[0][:-5] for v in ENTRIES.values()}
COMPARATOR_KEYS={'challenge_module','solution_module','theorem_names','definition_names','permitted_axioms','enable_nanoda'}
REQUIRED_COMPARATOR_KEYS={'challenge_module','solution_module','theorem_names','permitted_axioms'}
DECL_COMMAND=re.compile(r'^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*(?:(?:public|protected|noncomputable)[ \t]+)*(namespace|section|end|open|theorem|lemma|def|abbrev|opaque|instance|example|axiom|constant|inductive|structure|class|attribute)\b([^\n]*)',re.M)
def sha(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for b in iter(lambda:f.read(4*1024*1024),b''):h.update(b)
 return h.hexdigest()
def source_files():
 out=[]
 for p in ROOT.rglob('*'):
  rel=p.relative_to(ROOT)
  if any(x in {'.git','.lake','__pycache__'} for x in rel.parts):continue
  if p.is_symlink():raise ValueError('Source symlink: '+str(rel))
  if p.is_file():out.append(p)
 return out
def masked_code(text):
 return ''.join(t if k=='code' else ''.join('\n' if c=='\n' else ' ' for c in t) for k,t in pieces(text))
def imports(text):
 out=[]
 for line in masked_code(text).splitlines():
  m=re.match(r'\s*(?:(?:public|meta)\s+)*import\s+(?:all\s+)?(.+)',line)
  if m:out.extend(m.group(1).split())
 return out
def check_challenge_imports(rel,text):
 im=imports(text)
 if not im or any(m!='Mathlib' and not m.startswith('Mathlib.') for m in im):raise ValueError('A Challenge may import only Mathlib: '+rel)
def check_proof_tokens(rel,text,holes=None):
 for kind,token in command_tokens(text):
  if kind=='code' and (token in {'admit','axiom'} or (token=='sorry' and holes is None)):
   raise ValueError('Forbidden proof token: '+rel+':'+token)
 if holes is not None:check_challenge_text(text,holes)
def check_challenge_text(text,names):
 """Allow one final := by sorry for each listed theorem or instance, and no other hole."""
 if not names or len(names)!=len(set(names)):raise ValueError('Invalid challenge declaration set')
 code=masked_code(text);events=list(DECL_COMMAND.finditer(code));scopes=[];found=[]
 for i,event in enumerate(events):
  kind,tail=event.group(1),event.group(2).strip()
  if kind in {'namespace','section','end','open'} and event.group(0)[:1] in ' \t':raise ValueError('Indented challenge scope command')
  if kind in {'namespace','section'}:
   if (kind=='namespace' or tail) and not re.fullmatch(r"[^\W\d][\w'.]*",tail):raise ValueError('Unsupported challenge '+kind)
   scopes.append((kind,tail));continue
  if kind=='end':
   if not scopes:raise ValueError('Unmatched challenge end command')
   if tail!=scopes.pop()[1]:raise ValueError('Challenge scope end mismatch: '+tail)
   continue
  block=text[event.start():events[i+1].start() if i+1<len(events) else len(text)]
  tokens=command_tokens(block);holes=sum(t==('code','sorry') for t in tokens)
  if not holes:continue
  match=re.match(r"([^\W\d][\w'.]*)",tail)
  full='.'.join([name for scope,name in scopes if scope=='namespace']+[match.group(1)]) if match else ''
  if kind not in {'theorem','instance'} or full not in names:raise ValueError('Hole outside compared theorem: '+full)
  if holes!=1 or tokens[-4:]!=[('code',':'),('code','='),('code','by'),('code','sorry')]:
   raise ValueError('Challenge proof must be exactly := by sorry: '+full)
  found.append(full)
 if len(found)!=sum(t==('code','sorry') for t in command_tokens(text)) or sorted(found)!=sorted(names):raise ValueError('Challenge hole/declaration-set mismatch')
def check_challenge_config(path,spec,config):
 if not REQUIRED_COMPARATOR_KEYS<=set(config) or not set(config)<=COMPARATOR_KEYS:raise ValueError('Unsupported comparator configuration keys')
 if (config['challenge_module'],config['solution_module'])!=(path[:-5],ENTRIES[path][0][:-5]):raise ValueError('Challenge/Solution module mismatch')
 compared=spec['theorems']+spec['supporting']+spec['typing_facts']
 if len(compared)!=len(set(compared)) or config['theorem_names']!=compared or config.get('definition_names',[])!=[]:raise ValueError('Challenge/config declaration mismatch')
 if any(not re.fullmatch(r'DirectedDistances\.[\w.]+\._proof_[0-9]+',n) for n in spec['typing_facts']):raise ValueError('Unsupported typing fact')
 if set(config['permitted_axioms'])!={'propext','Quot.sound','Classical.choice'} or config.get('enable_nanoda') is not True:raise ValueError('Comparator axiom/kernel policy mismatch')
def allowed_entry_import(rel,m):
 if AUDIT_IMPORTS.get(rel)==m:return True
 return m.startswith('Palomar.Support.') and (rel=='Solution.lean' or rel.startswith('Palomar/Support/'))
def load_challenges():
 data=json.loads((ROOT/'verification/expected-challenge-holes.json').read_text())
 if data['schema_version']!=2 or set(data['challenges'])!=set(ENTRIES):raise ValueError('Challenge allowlist mismatch')
 for path,spec in data['challenges'].items():
  file=ROOT/path;text=file.read_text();solution,config,metadata,_=ENTRIES[path]
  if sha(file)!=spec['sha256']:raise ValueError('Changed approved challenge: '+path)
  if len(text.splitlines())>1000 or file.stat().st_size>100*1024:raise ValueError('Challenge size limit: '+path)
  check_challenge_config(path,spec,json.loads((ROOT/config).read_text()))
  check_proof_tokens(path,text,spec['theorems']+spec['supporting']);check_challenge_imports(path,text)
  if not (ROOT/solution).is_file():raise ValueError('Missing Solution: '+solution)
  status=json.loads((ROOT/metadata).read_text())['status'];holes=len(spec['theorems']+spec['supporting'])
  if any(status.get(k)!=v for k,v in {'sorry_count':0,'sorry_in_definitions':0,'challenge_sorry_count':holes}.items()):raise ValueError('Metadata proof-hole count mismatch: '+metadata)
  if [x['compared_declaration'] for x in status['main_results']]!=spec['theorems'] or any(x['comparator_config']!=config for x in status['main_results']):raise ValueError('Metadata main-result mismatch: '+metadata)
 return data['challenges']
def axiom_log(label,path):
 expected=json.loads((ROOT/'verification/expected-exports.json').read_text())
 text=Path(path).read_text();seen={}
 pattern=r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
 for m in re.finditer(pattern,text):
  name=m.group(1)
  if name in seen:raise ValueError('Duplicate axiom output: '+name)
  seen[name]=[x.strip() for x in (m.group(2) or '').split(',') if x.strip()]
 if set(seen)!=set(expected['probes'][label]):raise ValueError('Axiom export-set mismatch: '+label)
 actual=set(x for xs in seen.values() for x in xs)
 if not actual<=set(expected['allowed_axioms']) or 'sorryAx' in text:raise ValueError('Unexpected axioms: '+repr(actual))
 if re.search(r'(^|\n).*\berror:',text):raise ValueError('Lean error in axiom output')
 print(json.dumps({'probe':label,'exports':len(seen),'axioms':sorted(actual)}))
def check():
 manifest=json.loads((ROOT/'SOURCE-MANIFEST.json').read_text());files=source_files();expected=manifest['files'];actual={str(p.relative_to(ROOT)):p for p in files if p.name!='SOURCE-MANIFEST.json'}
 if set(actual)!=set(expected):raise ValueError('Public file-list mismatch')
 for n,p in actual.items():
  if p.suffix.lower() in FORBIDDEN_SUFFIXES:raise ValueError('Forbidden release artifact: '+n)
  if any(x in {'.aws','.codex','.claude','supplementary','Supplementary','paper','checkpoints','campaign'} for x in p.relative_to(ROOT).parts):raise ValueError('Excluded path: '+n)
  if sha(p)!=expected[n]['sha256'] or p.stat().st_size!=expected[n]['bytes']:raise ValueError('Changed release input: '+n)
  text=p.read_text()
  if BAD.search(text):raise ValueError('Private/credential reference: '+n)
 challenges=load_challenges()
 lean=[p for p in files if p.suffix=='.lean'];module_paths={str(p.relative_to(ROOT))[:-5].replace('/','.') for p in lean};graph={}
 for p in lean:
  rel=str(p.relative_to(ROOT));text=p.read_text();tokens=command_tokens(text)
  if len(text.splitlines())>10000:raise ValueError('Lean file exceeds 10000 physical lines: '+rel)
  if not tokens or tokens[0]!=('code','module'):raise ValueError('Missing module header: '+rel)
  check_proof_tokens(rel,text,challenges[rel]['theorems']+challenges[rel]['supporting'] if rel in challenges else None)
  if re.search(r'\b(?:debug\.skipKernelTC|debug\.skipRecursorCheck)\b',text):raise ValueError('Disabled kernel check: '+rel)
  im=imports(text)
  for m in im:
   if m+'.lean' in ENTRIES:raise ValueError('Challenge import is forbidden: '+rel+':'+m)
   if (m.startswith(('DirectedDistances.','verification.','Palomar.')) or m=='DirectedDistances') and m not in module_paths:raise ValueError('Missing project import: '+m)
   if m.startswith('Palomar.') or m in ENTRY_MODULES:
    if not allowed_entry_import(rel,m):raise ValueError('Solution or support import outside its entry: '+rel+':'+m)
   elif not (m=='DirectedDistances' or m.startswith(('DirectedDistances.','Mathlib.','Init.','Lean.')) or m in {'Mathlib','Init','Lean','verification.ConstantWindow','verification.SourceBoundaryDomain','verification.SourceBoundaryChanneled'}):raise ValueError('Undeclared import root: '+m)
  graph[rel[:-5].replace('/','.')]=[m for m in im if m in module_paths]
 seen=set();todo=['DirectedDistances']
 while todo:
  m=todo.pop()
  if m not in seen:seen.add(m);todo.extend(graph.get(m,[]))
 math={m for m in graph if m=='DirectedDistances' or m.startswith('DirectedDistances.')}
 if seen!=math:raise ValueError('Unnecessary/unreachable project modules: '+repr(sorted(math-seen)))
 corr=json.loads((ROOT/'CORRESPONDENCE.json').read_text());exp=json.loads((ROOT/'verification/expected-exports.json').read_text())
 if len(corr['entries'])!=90 or len({x['label'] for x in corr['entries']})!=90:raise ValueError('90-entry correspondence mismatch')
 if {d['declaration'] for r in corr['entries'] for d in r['exports']}!=set(exp['paper_exports']):raise ValueError('Paper export-set mismatch')
 for label,filename in PROBE_SOURCES.items():
  names=re.findall(r'^#print axioms (\S+)',(ROOT/'verification'/(filename+'.lean')).read_text(),re.M)
  if names!=exp['probes'][label]:raise ValueError('Probe source changed: '+label)
 for path,spec in challenges.items():
  if exp['probes'][ENTRIES[path][3]]!=spec['theorems']+spec['supporting']+spec['typing_facts']:raise ValueError('Challenge/solution audit-set mismatch: '+path)
 print(json.dumps({'status':'PASS','files':len(files),'lean_files':len(lean),'project_modules_reachable':len(seen),'paper_entries':90,'paper_exports':len(exp['paper_exports']),'semantic_roots':len(imports((ROOT/'DirectedDistances/DeliveryVerificationRoot.lean').read_text())),'challenge_files':len(challenges),'deliberate_compared_holes':sum(len(s['theorems']+s['supporting']) for s in challenges.values())}))
def main():
 p=argparse.ArgumentParser();p.add_argument('--axioms',choices=list(PROBE_SOURCES));p.add_argument('--log');a=p.parse_args()
 if a.axioms:
  if not a.log:p.error('--log is required with --axioms')
  axiom_log(a.axioms,a.log)
 else:check()
if __name__=='__main__':main()
