module
import Lean
import all Capstone.UniformDeletion
import all Capstone.Restoration
import all Capstone.SharpFrontier
import all Capstone.SharedFacts
import all Capstone.MandatoryKeys
import all Capstone.ProbeCommitment

namespace Capstone.Tests
private def oldCase : Case := ⟨⟨[1],[0]⟩,[0],.defendant⟩
private def family : Family where
  worlds := [0,1]
  keys := [0]
  record _ _ := oldCase
  inhabited := by decide
  distinct := by decide
  consistent _ _ := by decide
  valid _ _ _ _ := by decide
private def file : Filing := ⟨[0,1],[0]⟩
private def edited : Case := ⟨file,[1],.plaintiff⟩
private theorem repaired : Repairs family file .plaintiff 1 1 edited [0] :=
  ⟨rfl,fun a ha => ⟨ha,fun _ _ => rfl⟩,by decide,by decide,fun _ _ => (by decide : LegalReplyBounded 1 [] file edited)⟩
private theorem finite : SharedRepair family file .plaintiff 1 0 := by
  exact ⟨⟨file,[0],.plaintiff⟩,[],rfl,(fun _ h => False.elim (List.not_mem_nil h)),List.Pairwise.nil,Nat.le_refl _,
    fun _ _ => (by decide : LegalReplyBounded 1 [oldCase] file ⟨file,[0],.plaintiff⟩)⟩
private theorem shared : SharedProFacts family .plaintiff := fun _ _ _ _ _ _ _ => Iff.rfl
example : ¬ LegalReplyBounded 1 (retained family 0 []) file edited := by decide
example : Active file .plaintiff oldCase := by unfold Active; decide
example : ∃ U, Repairs family file .plaintiff 3 0 ⟨file,edited.ratio ++ U,.plaintiff⟩ [] :=
  (shared_restoration_upper_bound repaired).2 ((shared_restoration_upper_bound repaired).1.mp ⟨1,finite⟩)
example : SharedRepair family file .plaintiff 2 0 :=
  shared_pro_facts_collapse shared ⟨_,_,repaired⟩ ⟨1,finite⟩
example := uniform_deletion_discontinuity 3 (by decide)
example := shared_restoration_sharp_frontier 2 1 2 (by decide) (by decide)

open Lean Meta Elab Command
run_cmd do
  let config ← IO.ofExcept <| Json.parse (← IO.FS.readFile "comparator.json")
  let names ← IO.ofExcept <| config.getObjValAs? (Array String) "theorem_names"
  for s in names do
    let n := s.toName
    let axioms ← Lean.collectAxioms n
    unless axioms.all (fun a => a == ``propext || a == ``Quot.sound) do
      throwError "{n}: {axioms}"
    let info ← getConstInfo n
    let some value := info.value? true | throwError "missing proof for {n}"
    liftTermElabM do
      forallTelescope info.type fun vars _ => do
        let proof := value.beta vars
        let mut count : Nat := 0
        for v in vars do
          let decl ← v.fvarId!.getDecl
          if ← isProp decl.type then
            count := count + 1
            unless proof.containsFVar v.fvarId! do
              throwError "unused premise {decl.userName} in {n}"
        logInfo m!"{n}: {count} proof premises used; axioms {axioms}"
end Capstone.Tests

public def main : IO Unit := IO.println "Capstone checks passed."
