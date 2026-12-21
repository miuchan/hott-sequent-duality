import CubicalSignatureKaposiKovacsDisplayedComputedDoubleProductNativeExample

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample

open SignatureIdentityCompiler (Context Binder)
open SignatureSurface (Term MemberAt SectionAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm ExternalTheory)
open SignatureLexicalTypeClosure (Value)
open SignatureExternalProducts (Argument)
open SignatureKaposiKovacsDisplayedExternal (sourceDomain)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample
  (base terminalMap naturals numeral A)
open BasedIdentity (PointedFamily)

noncomputable section

private def terminalFamily : Displayed.{0,0} PresheafNat.terminal where
  fibre := fun _ => Unit
  restrict := fun v _ => v
  identity := fun _ => HEq.rfl
  compose := fun _ _ _ => HEq.rfl
  congruent := by intros; exact HEq.rfl

private def terminalKan : Kan Cofibrations.original terminalFamily.projection where
  compose box _ := ⟨box.upper, ()⟩
  atUpper _ _ := rfl
  natural _ _ _ := Sigma.ext (Unit.ext _ _) HEq.rfl
  full _ _ _ := Sigma.ext (Unit.ext _ _) (heq_of_eq (Unit.ext _ _))

def units (X : Context.{0}) : Fibrant.{1,0} X :=
  (show Fibrant.{0,0} PresheafNat.terminal from ⟨terminalFamily, terminalKan⟩).reindex (terminalMap X)

theorem units_reindex {X Y : Context.{0}} (change : Map Y X) : (units X).reindex change = units Y :=
  (show Fibrant.{0,0} PresheafNat.terminal from ⟨terminalFamily, terminalKan⟩).reindex_compose (terminalMap X) change

def singleton (X : Context.{0}) : Argument (units X) :=
  ⟨Term.named ⟨fun point => ⟨point, ()⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

def host : Host.{0} where
  external := ⟨fun X n => if n = 7 then some (units X) else some (naturals X),
    fun X n => if n = 4 then some ⟨units X, singleton X⟩ else some ⟨naturals X, numeral X n⟩⟩
  identity := ⟨fun _ _ => none, fun _ _ _ => False, by simp, Eq, fun _ _ => Classical.propDecidable _, id⟩
  smallProduct := fun _ _ => none

def unitCode : Term base russellUniverse.{0} := Term.named (units base).classify
def unitMember : MemberAt unitCode.name :=
  cast (congrArg SectionAt (Russell.decodeFibrant_classify (units base)).symm)
    (show SectionAt (units base) from ⟨(singleton base).term, fun _ => rfl⟩)

abbrev outerBinder := Binder.members unitCode.name unitMember.term.name unitMember.atParameter

def context (p m f : Value base) : Scope.{0} :=
  ⟨base, base, Map.identityMap _,
    [p, .core (.code unitCode), .core (.member unitCode.name unitMember), .core (.code A), m, f]⟩

abbrev emptySlot : Value base := .core (.code A)
abbrev prototype := context emptySlot emptySlot emptySlot
abbrev outerScope := prototype.underMotive outerBinder
abbrev outerExternal := units base
abbrev bodyScope := outerScope.underExternal outerExternal

abbrev forgetBody : Map bodyScope.total base :=
  (sourceDomain outerScope outerExternal).family.projection.thenMap outerBinder.forget

private def outerUnitArgument : Argument (sourceDomain outerScope outerExternal) :=
  ExternalTheory.pullArgument outerScope.parameters (singleton base)

def sectionBody : Map base bodyScope.total :=
  outerBinder.refl.thenMap outerUnitArgument.term.name

theorem section_body_left : sectionBody.thenMap forgetBody = Map.identityMap base := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg outerBinder.forget.apply (outerUnitArgument.over (outerBinder.refl.apply point))).trans
    (outerBinder.refl_over point)

private theorem unit_fibre_ext (family : Fibrant.{1,0} base) (white : family = units base)
    {d : Nat} (a b : family.family.total.At d) (same : a.1 = b.1) : a = b := by
  subst family
  exact Sigma.ext same (heq_of_eq (Unit.ext _ _))

private theorem old_path_unit {d : Nat} (point : outerScope.total.At d) :
    point = outerBinder.refl.apply point.parameter := by
  apply PointedFamily.Based.equal (data := outerBinder.pointed) (first := point) (next := outerBinder.refl.apply point.parameter) rfl
  exact unit_fibre_ext (Russell.decodeFibrant unitCode.name) (Russell.decodeFibrant_classify (units base))
    _ _ (point.along.trans (outerBinder.refl.apply point.parameter).along.symm)

theorem section_body_right : forgetBody.thenMap sectionBody = Map.identityMap bodyScope.total := by
  apply Map.equal_of_apply_eq
  intro d point
  apply Sigma.ext
  · change outerBinder.refl.apply (outerScope.parameters.apply point.1) = point.1
    exact (old_path_unit point.1).symm
  · exact heq_of_eq (Unit.ext _ _)

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample
