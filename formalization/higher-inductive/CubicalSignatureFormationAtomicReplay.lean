import CubicalSignatureLexicalTypeClosure
import CubicalSignatureMemberIdentitySubstitution
import CubicalPresheafPathBaseChange

namespace NatCubical.Glue.Sections.SignatureFormationAtomicReplay

open BoundSides (CubeSub)
open SignatureIdentityCompiler (CodeIdentity Context MemberIdentity)
open SignatureSurface (Term)
open SignatureLargeFormations (Formed)
open SignatureLexicalTypeClosure (TypeForm)

universe u w

noncomputable section

variable {Γ Δ : Context.{u}}

def formedKan : (formation : Formed Γ) → Kan Cofibrations.original formation.projection
  | .small family => family.kan
  | .large family => family.kan

/-- A Cartesian square comparing the actual formed types, preserving
the chosen Kan operations as well as the underlying displayed fibres. -/
structure Cartesian (change : Map Δ Γ) (old : Formed Γ) (next : Formed Δ) where
  project : FamilyMap next.projection old.projection change
  lift : project.Lift
  preserves : project.Preserves (formedKan next) (formedKan old)

section Strict

variable (change : Map Δ Γ) {old : Fibrant.{u+1,w} Γ} {next : Fibrant.{u+1,w} Δ}
  (same : old.reindex change = next)

def fibrantMap : FamilyMap next.family.projection old.family.projection change :=
  old.family.realizedMap change (congrArg Fibrant.family same)

def fibrantLift : (fibrantMap change same).Lift :=
  old.family.realizedLift change (congrArg Fibrant.family same)

theorem fibrantPreserves : (fibrantMap change same).Preserves next.kan old.kan := by
  cases same
  exact old.reindex_preserves change

end Strict

variable (change : Map Δ Γ)

theorem universeFamily_reindex :
    (Formed.universeFamily Γ).reindex change = Formed.universeFamily Δ := by
  unfold Formed.universeFamily
  exact Russell.fibrantUniverse.reindex_compose _ change

def typeUniverse :
    Cartesian change (TypeForm.universeType : TypeForm Γ).formed (TypeForm.universeType : TypeForm Δ).formed :=
  let equal := universeFamily_reindex change
  ⟨fibrantMap change equal, fibrantLift change equal, fibrantPreserves change equal⟩

theorem decodedFamily_reindex (old : Term Γ russellUniverse.{u}) (next : Term Δ russellUniverse.{u})
    (name : next.name = change.thenMap old.name) :
    (Russell.decodeFibrant old.name).reindex change = Russell.decodeFibrant next.name :=
  ((⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{u+1,u} russellUniverse.{u}).reindex_compose old.name change).trans
    (congrArg Russell.decodeFibrant name.symm)

def decoded (old : Term Γ russellUniverse.{u}) (next : Term Δ russellUniverse.{u})
    (name : next.name = change.thenMap old.name) :
    Cartesian change (TypeForm.decoded old).formed (TypeForm.decoded next).formed :=
  let equal := decodedFamily_reindex change old next name
  ⟨fibrantMap change equal, fibrantLift change equal, fibrantPreserves change equal⟩

section CodeLine

variable (original : CodeIdentity Γ) (next : CodeIdentity Δ)
  (firstName : next.first = change.thenMap original.first)
  (nextName : next.next = change.thenMap original.next)

def codeLinePull : PathLine.LinePull original.line change change where
  line sample := Δ.restrict sample CubeSub.weaken
  natural := restrict_weaken_lift Δ
  over sample := (change.natural sample CubeSub.weaken).symm

set_option hygiene false in
local notation "AmbientMap" => fibrantMap change (universeFamily_reindex change)
set_option hygiene false in
local notation "AmbientLift" => fibrantLift change (universeFamily_reindex change)
set_option hygiene false in
local notation "Pulled" => (codeLinePull change original).path (AmbientMap) (AmbientLift)

include firstName nextName in
theorem code_endpoint_projects (side : Bool) {d : Nat} (sample : Δ.At d) :
    (AmbientMap).value.apply ((next.line.endpoint side).apply sample) =
      (original.line.endpoint side).apply (change.apply sample) := by
  let entry := (next.line.endpoint side).apply sample
  have parameter : ((AmbientMap).value.apply entry).1 = change.apply sample :=
    ((AmbientMap).over entry).trans (congrArg change.apply (by cases side <;> rfl))
  have payload : ((AmbientMap).value.apply entry).2 = entry.2 :=
    eq_of_heq ((Formed.universeFamily Γ).family.realizedMap_value change
      (congrArg Fibrant.family (universeFamily_reindex change)) entry)
  have oldParameter : ((original.line.endpoint side).apply (change.apply sample)).1 = change.apply sample := by
    cases side <;> rfl
  apply Sigma.ext (parameter.trans oldParameter.symm)
  apply heq_of_eq
  cases side
  · exact payload.trans (congrArg (fun code => code.apply sample) firstName)
  · exact payload.trans (congrArg (fun code => code.apply sample) nextName)

include firstName nextName in
/-- The pulled path line agrees with the line determined by the two
independently read endpoint names. -/
theorem code_line_exact : (Pulled) = next.line := by
  refine MemberIdentity.pathLine_ext (fun _ => rfl) ?_
  intro side
  apply Map.equal_of_apply_eq
  intro d sample
  apply (AmbientLift).ext
  · exact ((Pulled).endpoint_at side sample).trans (next.line.endpoint_at side sample).symm
  · exact ((codeLinePull change original).endpoint_maps (AmbientMap) (AmbientLift) side sample).trans
      (code_endpoint_projects change original next firstName nextName side sample).symm

private def lineCartesian (line : PathLine Δ (Formed.universeFamily Δ).family.projection)
    (same : (Pulled) = line) :
    Cartesian change (.large (original.line.fibrant (Formed.universeFamily Γ).kan))
      (.large (line.fibrant (Formed.universeFamily Δ).kan)) := by
  cases same
  exact ⟨(codeLinePull change original).pathMap (AmbientMap) (AmbientLift),
    (codeLinePull change original).pathLift (AmbientMap) (AmbientLift),
    (codeLinePull change original).pathMap_preserves (AmbientMap) (AmbientLift)
      (fibrantPreserves change (universeFamily_reindex change))⟩

private theorem lineCartesian_cube (line : PathLine Δ (Formed.universeFamily Δ).family.projection)
    (same : (Pulled) = line) {d : Nat} (sample : line.displayed.total.At d) :
    (((lineCartesian change original line same).project.value.apply sample).2.value).2 = sample.2.value.2 := by
  cases same
  exact eq_of_heq ((Formed.universeFamily Γ).family.realizedMap_value change
    (congrArg Fibrant.family (universeFamily_reindex change)) sample.2.value)

end CodeLine

/-- Changing the actual endpoint names gives the Cartesian square
for the formed universe identity, with preservation of its path
composition. -/
def codeIdentity
    (oldFirst oldLast : Term Γ russellUniverse.{u}) (newFirst newLast : Term Δ russellUniverse.{u})
    (firstName : newFirst.name = change.thenMap oldFirst.name)
    (lastName : newLast.name = change.thenMap oldLast.name) :
    Cartesian change (TypeForm.codeIdentity oldFirst oldLast).formed (TypeForm.codeIdentity newFirst newLast).formed :=
  let old : CodeIdentity Γ := ⟨oldFirst.name, oldLast.name⟩
  let next : CodeIdentity Δ := ⟨newFirst.name, newLast.name⟩
  lineCartesian change old next.line (code_line_exact change old next firstName lastName)

/-- The projection retains the whole selected cube of universe codes. -/
theorem codeIdentity_cube
    (oldFirst oldLast : Term Γ russellUniverse.{u}) (newFirst newLast : Term Δ russellUniverse.{u})
    (firstName : newFirst.name = change.thenMap oldFirst.name)
    (lastName : newLast.name = change.thenMap oldLast.name)
    {d : Nat} (sample : (TypeForm.codeIdentity newFirst newLast).formed.total.At d) :
    (((codeIdentity change oldFirst oldLast newFirst newLast firstName lastName).project.value.apply sample).2.value).2 =
      sample.2.value.2 :=
  lineCartesian_cube change (⟨oldFirst.name, oldLast.name⟩ : CodeIdentity Γ)
    ((⟨newFirst.name, newLast.name⟩ : CodeIdentity Δ).line)
    (code_line_exact change ⟨oldFirst.name, oldLast.name⟩ ⟨newFirst.name, newLast.name⟩ firstName lastName) sample

end
end NatCubical.Glue.Sections.SignatureFormationAtomicReplay
