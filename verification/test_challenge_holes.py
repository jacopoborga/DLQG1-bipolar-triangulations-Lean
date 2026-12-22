"""Negative controls for the checks on the two Challenge files."""
import copy,json,sys,unittest
from pathlib import Path
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'scripts'))
from check_release import ENTRIES,ROOT,allowed_entry_import,check_challenge_config,check_challenge_imports,check_challenge_text,check_proof_tokens,load_challenges
BASE='module\nnamespace Test\ntheorem result : True := by\n  sorry\nend Test\n'
class ChallengeHoles(unittest.TestCase):
 def bad(self,text,names=('Test.result',)):
  with self.assertRaises(ValueError):check_proof_tokens('Challenge.lean',text,list(names))
 def test_listed_final_hole_is_accepted(self):check_proof_tokens('Challenge.lean',BASE,['Test.result'])
 def test_hole_outside_a_challenge_is_rejected(self):
  for path in ('DirectedDistances/Example.lean','Solution.lean','Palomar/Support/Example.lean'):
   with self.subTest(path=path),self.assertRaises(ValueError):check_proof_tokens(path,BASE)
 def test_steps_around_the_hole_are_rejected(self):
  self.bad(BASE.replace('  sorry','  skip\n  sorry'));self.bad(BASE.replace('  sorry','  sorry\n  trivial'))
 def test_unlisted_renamed_or_missing_hole_is_rejected(self):
  self.bad(BASE.replace('end Test','theorem extra : True := by sorry\nend Test'))
  self.bad(BASE.replace('result :','different :'));self.bad(BASE,['Test.result','Test.other'])
  self.bad(BASE.replace('\n  sorry',' trivial'));self.bad(BASE,[]);self.bad(BASE,['Test.result','Test.result'])
 def test_hole_in_a_definition_is_rejected(self):
  self.bad(BASE+'def extra : True := by sorry\n');self.bad(BASE.replace('theorem result','def result'))
 def test_listed_instance_is_accepted_and_unnamed_instance_is_rejected(self):
  check_challenge_text(BASE.replace('theorem result','instance result'),['Test.result'])
  self.bad(BASE.replace('theorem result','instance'))
 def test_axiom_and_admit_are_rejected(self):
  self.bad(BASE+'axiom bad : False\n');self.bad(BASE.replace('sorry','admit'))
 def test_comments_are_ignored(self):
  check_challenge_text(BASE.replace('  sorry','  /- sorry /- admit -/ -/ sorry'),['Test.result'])
 def test_scopes_give_full_names(self):
  check_challenge_text('module\n@[expose] public noncomputable section\nnamespace A.B\nsection\ntheorem before : True := by sorry\nend\nsection Named\ntheorem C.after : True := by sorry\nend Named\nend A.B\nnamespace D\ntheorem last : True := by sorry\nend D\n',['A.B.before','A.B.C.after','D.last'])
 def test_scope_errors_are_rejected(self):
  self.bad(BASE+'end Other\n');self.bad(BASE.replace('end Test','end Wrong'))
  for command in ('namespace Hidden','section Hidden','end Test'):
   with self.subTest(command=command):self.bad(BASE.replace('  sorry','  sorry\n  '+command))
 def test_only_mathlib_imports(self):
  check_challenge_imports('Challenge.lean','module\npublic import Mathlib\n')
  for line in ('','public import DirectedDistances','import Lean','public import Mathlib\nimport Palomar.Support.BusemannModel','public import Solution'):
   with self.subTest(line=line),self.assertRaises(ValueError):check_challenge_imports('Challenge.lean','module\n'+line+'\n')
 def test_solution_and_support_imports(self):
  for rel,m,ok in (('Solution.lean','Palomar.Support.BusemannScaling',True),('Palomar/Support/BusemannModel.lean','Palomar.Support.BusemannSource',True),('verification/PalomarBusemannAxioms.lean','Solution',True),('verification/PalomarFiniteAxioms.lean','SolutionFinite',True),('SolutionFinite.lean','Palomar.Support.BusemannModel',False),('DirectedDistances/Example.lean','Palomar.Support.BusemannModel',False),('Solution.lean','SolutionFinite',False),('verification/PalomarFiniteAxioms.lean','Solution',False)):
   with self.subTest(rel=rel,m=m):self.assertEqual(allowed_entry_import(rel,m),ok)
class Configurations(unittest.TestCase):
 def test_changed_configurations_are_rejected(self):
  for path,spec in load_challenges().items():
   good=json.loads((ROOT/ENTRIES[path][1]).read_text());check_challenge_config(path,spec,good)
   def drop(c):c['theorem_names'].pop()
   def reorder(c):c['theorem_names'].reverse()
   def add(c):c['theorem_names'].append('Other.result')
   def axioms(c):c['permitted_axioms'].append('sorryAx')
   def nanoda(c):c['enable_nanoda']=False
   def definitions(c):c['definition_names']=['Other.definition']
   def challenge(c):c['challenge_module']='Other'
   def solution(c):c['solution_module']='Other'
   def key(c):c['unknown']=1
   for change in (drop,reorder,add,axioms,nanoda,definitions,challenge,solution,key):
    bad=copy.deepcopy(good);change(bad)
    with self.subTest(path=path,change=change.__name__),self.assertRaises(ValueError):check_challenge_config(path,spec,bad)
 def test_changed_challenge_text_is_rejected(self):
  for path,spec in load_challenges().items():
   text=(ROOT/path).read_text();names=spec['theorems']+spec['supporting'];check_challenge_text(text,names)
   for name in names:
    with self.subTest(name=name),self.assertRaises(ValueError):check_challenge_text(text,[n for n in names if n!=name])
if __name__=='__main__':unittest.main()
