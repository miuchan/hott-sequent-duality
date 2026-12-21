import CubicalSignatureKaposiKovacsExternalParameterReplay
import CubicalSignatureNativePrefixSignedCornerCharts
import CubicalPresheafPiBaseChangeCoherence
import CubicalPresheafPathBaseChangeCoherence

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsGuardScopeCharts

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term Synthesized)
open SignatureLargeFormations (Formed)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureKaposiKovacsScopedVariableReplay (Renaming)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureNativePrefixSignedCornerCharts (Guard restrictScope lexicalMap)
open SignatureNativeGuardedCellFilling (inclusion)
open SignatureFormationRecheck (FormationChart)
open SignatureFormationProductReplay (Cartesian)
open SignatureFormedValueReplay (CoreChart ValueChart)
open SignatureLexicalChartReindex (observe_weaken)
open SignatureBoundUniverseReplay (namedCodeProof_reads)

universe u v

noncomputable section

variable {X : Context.{u}}

private theorem realizedIdentity (display : Displayed.{u+1,v} X)
    (proof : display.reindex (Map.identityMap X) = display) :
    (display.realizedMap (Map.identityMap X) proof).value = Map.identityMap display.total :=
  Map.equal_of_apply_eq fun point => Sigma.ext ((display.realizedMap _ proof).over point)
    (display.realizedMap_value _ proof point)

private theorem universeIdentity :
    (FormationChart.universe (Map.identityMap X)).cartesian.map.value =
      Map.identityMap (TypeForm.universeType : TypeForm X).formed.total :=
  realizedIdentity (Formed.universeFamily X).family
    (congrArg Fibrant.family (SignatureFormationAtomicReplay.universeFamily_reindex (Map.identityMap X)))

private theorem decodedIdentity (code : Term X russellUniverse.{u}) :
    (Cartesian.decoded (Map.identityMap X) code code rfl).map.value =
      Map.identityMap (Russell.decodeFibrant code.name).family.total :=
  (congrArg FamilyMap.value (Cartesian.decoded_map (Map.identityMap X) code code rfl)).trans
    (realizedIdentity (Russell.decodeFibrant code.name).family (Russell.decodeFibrant code.name).family.reindex_identity)

private theorem codeIdentity (first last : Term X russellUniverse.{u}) :
    (FormationChart.codeIdentity (Map.identityMap X) (oldFirst := first) (newFirst := first)
      (oldLast := last) (newLast := last) rfl rfl).cartesian.map.value =
      Map.identityMap (TypeForm.codeIdentity first last).formed.total := by
  let square := (SignatureFormationAtomicReplay.codeIdentity (Map.identityMap X) first last first last rfl rfl).project
  apply Map.equal_of_apply_eq
  intro d original
  let moved := square.value.apply original
  have same : moved.1 = original.1 := square.over original
  have line : moved.2.value.1 = original.2.value.1 :=
    moved.2.atLine.trans ((congrArg (fun parameter => X.restrict parameter BoundSides.CubeSub.weaken) same).trans
      original.2.atLine.symm)
  have codes : moved.2.value.2 = original.2.value.2 :=
    SignatureFormationAtomicReplay.codeIdentity_cube (Map.identityMap X) first last first last rfl rfl original
  exact Sigma.ext same (PathLine.Member.heq_value same (Sigma.ext line (heq_of_eq codes)))

private theorem productIdentity {domain : Fibrant.{u+1,u} X} {body : Formed domain.family.total}
    (first : Cartesian (Map.identityMap X) (.small domain) (.small domain))
    (next : Cartesian first.map.value body body)
    (firstIdentity : first.map.value = Map.identityMap _)
    (nextIdentity : next.map.value = Map.identityMap _) :
    (first.product next).map.value = Map.identityMap (Formed.product domain body).total := by
  rcases first with ⟨firstMap, firstLift⟩
  have same : firstMap = FamilyMap.identityFamily domain.family.projection :=
    FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) firstIdentity
  subst firstMap
  rcases next with ⟨nextMap, nextLift⟩
  have same : nextMap = FamilyMap.identityFamily body.projection :=
    FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) nextIdentity
  subst nextMap
  cases body <;> exact congrArg FamilyMap.value (DependentProduct.productMap_identity firstLift)

private def IdentityAt {X : Context.{u}} (form : TypeForm X) (base : Map X X) :=
  {chart : FormationChart base form form // chart.cartesian.map.value = Map.identityMap form.formed.total}

private def chartAlongIdentity {X : Context.{u}} (form : TypeForm X) (base : Map X X)
    (same : base = Map.identityMap X) (identity : IdentityAt form (Map.identityMap X)) : IdentityAt form base :=
  same.symm ▸ identity

/-- The exact chart of a historical formation against itself has the
    identity as its Cartesian total map, including at both product
    formers and the universe code-line former. -/
def formationIdentity {X : Context.{u}} (form : TypeForm X) : IdentityAt form (Map.identityMap X) := by
  induction form with
  | universeType => exact ⟨.universe _, universeIdentity⟩
  | decoded code => exact ⟨.decoded _ rfl, decodedIdentity code⟩
  | codeIdentity first last => exact ⟨.codeIdentity _ rfl rfl, codeIdentity first last⟩
  | @inductiveProduct C code body recursive =>
    let domain := Cartesian.decoded (Map.identityMap C) code code rfl
    let child := chartAlongIdentity body domain.map.value (decodedIdentity code) recursive
    exact ⟨.inductiveProduct rfl child.val, productIdentity domain child.val.cartesian (decodedIdentity code) child.property⟩
  | @externalProduct C domain body recursive =>
    let binder : Cartesian (Map.identityMap C) (.small domain) (.small domain) :=
      ⟨FamilyMap.identityFamily domain.family.projection, FamilyMap.identityLift domain.family.projection⟩
    exact ⟨.externalProduct binder recursive.val, productIdentity binder recursive.val.cartesian rfl recursive.property⟩

variable {Y : Context.{u}}

/-- Core weakening carries the whole code path, including both named
    endpoints, as well as decoded members and bare codes. -/
theorem core_weakens (change : Map Y X) (value : Synthesized X) :
    CoreChart change value (SignatureLexical.weaken change value) := by
  cases value with
  | code name => exact .code rfl
  | member code member => exact .member ⟨rfl, observe_weaken change member⟩
  | codePath identity path =>
    exact .line (namedCodeProof_reads ((SignatureLexical.largeLine identity path).substitute change))

/-- No premise about an earlier declaration or its type former is
    needed to compare all native values with their actual weakening. -/
theorem value_weakens (change : Map Y X) (value : Value X) : ValueChart change value (value.weaken change) := by
  cases value with
  | core entry => exact .core (core_weakens change entry)
  | bound type term over =>
    rcases type with ⟨history, form, parameter⟩
    let compared := formationIdentity form
    have named : (change.thenMap term.name).thenMap compared.val.cartesian.map.value =
        change.thenMap term.name :=
      congrArg (fun map => (change.thenMap term.name).thenMap map) compared.property
    exact .bound (.along (firstAt := over) (shiftedAt := fun point => over (change.apply point))
      compared.val rfl named)

/-- Every old lexical slot is present at the same identity address on
    the original restricted face, including a large product head. -/
def restrictRenaming (scope : Scope.{u}) (face : Guard scope.base) :
    Renaming scope (restrictScope scope face) where
  change := lexicalMap scope face
  index := id
  lookup found :=
    ⟨_, List.getElem?_map.trans (congrArg (Option.map (Value.weaken (lexicalMap scope face))) found),
      value_weakens (lexicalMap scope face) _⟩

/-- The two-zone face restriction uses the actual guard inclusion at
    the external base and the actual lexical inclusion on the total. -/
def restrictChange (scope : Scope.{u}) (face : Guard scope.base) :
    ScopeChange scope (restrictScope scope face) where
  base := inclusion face
  rename := restrictRenaming scope face
  parameters := rfl

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsGuardScopeCharts
