import CubicalSignatureMixedMappingSpaces

namespace NatCubical.Glue.Sections.SignatureMixedUniverseObstruction

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawSignature checkSignature)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsTerminalFields (genericUniverse)
open SignatureKaposiKovacsLargeGuardedFields (Graph universeGraph)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureMixedParametricInitiality (Frame Seeds)
open SignatureMixedFramePullbacks (ChartCover)
open SignatureMixedMappingSpaces (chartComponents mixedComponents project)
open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open PrefixLimits.CoverModels.OperationalHypercovers (Cocycle)
open PrefixLimits.CoverModels.RoofNerves
open DeclarativeRaw.Named (Names)

noncomputable section

/-- The common external presheaf has one point in every cube degree. -/
def base : Context.{0} where
  At _ := ULift.{1} Unit
  restrict point _ := point
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

def scope : Scope.{0} := Scope.empty base
def signature : RawSignature := [.typeUniverse]
abbrev finish := scope.bind .universeType

/-- The original native checker accepts the single declaration `X : U`. -/
theorem source_accepts (host : Host.{0}) : checkSignature host scope signature = some finish := rfl

def originalFields (host : Host.{0}) : Fields host scope signature :=
  .extend .universeType (.typeUniverse scope) (.empty finish)

private def emptyDisplayed : Displayed.{1,0} base where
  fibre _ := Empty
  restrict value _ := nomatch value
  identity value := nomatch value
  compose value _ _ := nomatch value
  congruent value _ := nomatch value

def emptyFamily : Fibrant.{1,0} base :=
  ⟨emptyDisplayed, {
    compose box _ := nomatch box.cap.2
    atUpper box _ := nomatch box.cap.2
    natural box _ _ := nomatch box.cap.2
    full box _ _ := nomatch box.cap.2 }⟩

def unitFamily : Fibrant.{1,0} base :=
  (PresheafNat.discreteMotive (fun _ => Unit)).reindex ⟨fun _ => 0, fun _ _ => rfl⟩

abbrev emptyCode : Map base russellUniverse.{0} := emptyFamily.classify
abbrev unitCode : Map base russellUniverse.{0} := unitFamily.classify

def asFrame (code : Map base russellUniverse.{0}) : Frame finish :=
  ⟨scope, (universeGraph (Map.identityMap base) code).lift⟩

abbrev emptyFrame : Frame finish := asFrame emptyCode
abbrev unitFrame : Frame finish := asFrame unitCode

private abbrev observation := (genericUniverse scope).name

private def formedUniverseCode : Map (TypeForm.universeType (Γ := base)).formed.total russellUniverse.{0} :=
  ⟨fun point => point.2, fun _ _ => rfl⟩

/-- Both charts are names of the actual universe field, as witnessed
    by its original generic code projection. -/
theorem frame_observes (code : Map base russellUniverse.{0}) : (asFrame code).chart.thenMap observation = code := by
  have selected := Graph.lift_value (universeGraph (Map.identityMap base) code)
  exact congrArg (fun map => map.thenMap formedUniverseCode) selected

theorem codes_distinct (first last : base.At 0) : emptyCode.apply first ≠ unitCode.apply last := by
  intro same
  have fibres := congrArg (fun code : RussellCode.{0} 0 => code.family.fibre (genericCube 0)) same
  change Empty = Unit at fibres
  have impossible : Empty := fibres.symm ▸ ()
  exact impossible.elim

private def originalMap : FamilyMap emptyFamily.family.projection unitFamily.family.projection (Map.identityMap base) where
  value := {
    apply := fun point => nomatch point.2
    natural := fun point _ => nomatch point.2 }
  over point := nomatch point.2

/-- An ordinary semantic map of the one declared sort is an actual
    fibrewise map between the two decoded families over the same base. -/
def nativeMap : FamilyMap (Russell.decodeFibrant emptyCode).family.projection
    (Russell.decodeFibrant unitCode).family.projection (Map.identityMap base) := by
  rw [Russell.decodeFibrant_classify, Russell.decodeFibrant_classify]
  exact originalMap

theorem nativeMap_preserves : nativeMap.Preserves (Russell.decodeFibrant emptyCode).kan (Russell.decodeFibrant unitCode).kan := by
  intro degree box allowed
  have empty : Empty := by
    have family := Russell.decodeFibrant_classify emptyFamily
    have fibres : (Russell.decodeFibrant emptyCode).family.fibre box.cap.1 = Empty :=
      congrArg (fun selected : Fibrant.{1,0} base => selected.family.fibre box.cap.1) family
    exact cast fibres box.cap.2
  exact empty.elim

private theorem chart_pair_conflict {probe : Frame finish}
    (point : probe.scope.total.At 0) (toEmpty : Frame.Arrow probe emptyFrame) (toUnit : Frame.Arrow probe unitFrame) : False := by
  have first : ((probe.chart.thenMap observation).apply point) = emptyCode.apply (toEmpty.map.apply point) := by
    exact ((congrArg (fun name => (name.thenMap observation).apply point) toEmpty.same).symm.trans
      (congrArg (fun name => name.apply (toEmpty.map.apply point)) (frame_observes emptyCode)))
  have last : ((probe.chart.thenMap observation).apply point) = unitCode.apply (toUnit.map.apply point) := by
    exact ((congrArg (fun name => (name.thenMap observation).apply point) toUnit.same).symm.trans
      (congrArg (fun name => name.apply (toUnit.map.apply point)) (frame_observes unitCode)))
  exact codes_distinct (toEmpty.map.apply point) (toUnit.map.apply point) (first.symm.trans last)

/-- The chart arrow would identify the two codes already at a vertex. -/
theorem no_chart_arrow (arrow : Frame.Arrow emptyFrame unitFrame) : False :=
  chart_pair_conflict (probe := emptyFrame) (show base.At 0 from ⟨()⟩) (Frame.id emptyFrame) arrow

theorem frames_distinct : emptyFrame ≠ unitFrame :=
  fun same => no_chart_arrow (same ▸ Frame.id emptyFrame)

/-- A covered left leg supplies an apex vertex. Both actual chart
    squares at that vertex would identify the empty and unit codes. -/
theorem no_chart_roof (roof : Cocycle (D := Frame.category finish) (ChartCover (finish := finish)) emptyFrame unitFrame) : False := by
  obtain ⟨point, _⟩ := roof.cover 0 ⟨()⟩
  exact chart_pair_conflict point roof.left roof.right

theorem no_localized_chart_map (arrow : (chartComponents finish).Hom emptyFrame unitFrame) : False :=
  Quotient.inductionOn arrow no_chart_roof

/-- This roof nerve is empty in every dimension. -/
theorem no_chart_roof_simplex {n : Nat} (data : Nerve.Simplex
    (Cocycle.category (D := Frame.category finish) (ChartCover (finish := finish)) emptyFrame unitFrame) n) : False :=
  no_chart_roof (data.obj ⟨0, Nat.zero_lt_succ n⟩)

section Mixed

open SignatureVaryingMixedModels (freeAt)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {original terminal : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
  (chain : AdaptiveSequential.Chain original terminal) (seeds : Seeds original finish)

/-- Passing to the actual mixed roof localization does not create the
    native map between these frames, even with free ordinary rows. -/
theorem no_localized_mixed_map
    (arrow : (mixedComponents chain seeds).Hom (freeAt chain seeds emptyFrame) (freeAt chain seeds unitFrame)) : False :=
  no_localized_chart_map ((project chain seeds).map arrow)

end Mixed

end
end NatCubical.Glue.Sections.SignatureMixedUniverseObstruction
