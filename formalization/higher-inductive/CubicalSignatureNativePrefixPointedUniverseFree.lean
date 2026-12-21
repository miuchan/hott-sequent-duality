import CubicalSignatureNativePrefixGuardedEndpointPaths
import CubicalSignatureNativeMixedCodeLineEvaluated
import CubicalSignatureNativePrefixUniverseInitiality

namespace NatCubical.Glue.Sections.SignatureNativePrefixPointedUniverseFree

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixUniverseShapes (weaken)
open SignatureNativeMixedCodeLineEvaluated (declared declared_paths declared_matching)
open SignatureNativePrefixEndpointTotals (ofExact)
open SignatureNativePrefixGuardedEndpoints (Rule Model Arrow category)
open SignatureNativePrefixBoundarySystems (empty)
open SignatureNativePrefixRuleCompilation (guardShape)
open SignatureNativePointedRoofs (unitFamily)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open CertifiedRoofEndpointChange (StrictAdjunction)
open GuardedDerivedInitiality (Initial nerveContraction)

universe u

noncomputable section

variable {B : Context.{u}} (before : Prefix B) (S : Shape before.paths)

def pointProfile : Context.{u} where
  At _ := PUnit
  restrict point _ := point
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := fun {_ _} _ {_ _} _ => rfl

private abbrev argument := weaken S S

def parameter : Morphism (argument before S) (external (before.adjoinUniverse S).paths pointProfile) where
  map _ := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
  natural _ := rfl
  preserves _ := rfl

abbrev motion := ofExact (declared before S) (declared_paths before S)

namespace Profile

variable {K : Context.{u}} (profileMap : Morphism (argument before S) (external (before.adjoinUniverse S).paths K))

private theorem noGuard {X : (before.adjoinUniverse S).models.Obj} {d : Nat}
    (point : ((guardShape _ profileMap (empty K)).space X).At d) : False :=
  Extent.empty_elim point.property

/-- A section of the actual declared universe at its original arity,
    with no prescribed boundary and with the identity result index. -/
def rule : Rule (declared before S) (motion before S) where
  profile := K
  input := argument before S
  parameter := profileMap
  face := empty K
  result := Morphism.id (argument before S)
  boundary := {
    map _ := ⟨fun point => (noGuard before S profileMap point).elim, fun point _ => (noGuard before S profileMap point).elim⟩
    natural _ := Map.equal_of_apply_eq fun point => (noGuard before S profileMap point).elim
    preserves _ := Map.equal_of_apply_eq fun point => (noGuard before S profileMap point).elim }
  describes := Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun point => (noGuard before S profileMap point).elim)

private def pointOfUnit (A : Context.{u}) : Map A (unitFamily A).family.total :=
  ⟨fun point => ⟨point, PUnit.unit⟩, fun _ _ => rfl⟩

private theorem unit_eta (A : Context.{u}) {d : Nat} (point : (unitFamily A).family.total.At d) :
    (pointOfUnit A).apply point.1 = point := by
  rcases point with ⟨point, ⟨⟩⟩
  rfl

/-- Freely adjoining the point replaces the earlier empty universe by
    the unit family carrying its generic section. -/
def freeAt (source : before.models.Obj) : Model (rule before S profileMap) where
  old := ⟨source, unitFamily (S.space source)⟩
  value := pointOfUnit (S.space source)
  over := rfl
  onBoundary := Map.equal_of_apply_eq fun point => (noGuard before S profileMap point).elim

variable {source : before.models.Obj} (target : Model (rule before S profileMap))
  (previous : before.models.Hom source target.old.old)

/-- The specified earlier arrow extends by evaluating the target section
    on every original parameter. -/
def lift : Arrow (freeAt before S profileMap source) target where
  old := ⟨previous, ⟨((unitFamily (S.space source)).family.projection.thenMap (S.change previous)).thenMap target.value, by
    intro d point
    exact congrArg (fun map => map.apply ((S.change previous).apply point.1)) target.over⟩⟩
  preserves := rfl

theorem lift_over : (lift before S profileMap target previous).old.old = previous := rfl

theorem lift_unique (candidate : Arrow (freeAt before S profileMap source) target) (over : candidate.old.old = previous) :
    candidate = lift before S profileMap target previous := by
  apply Arrow.ext
  apply SignatureNativePrefixUniverseModels.Arrow.ext over
  apply Map.equal_of_apply_eq
  intro d point
  have reads := congrArg (fun map => map.apply point.1) candidate.preserves
  exact (congrArg candidate.old.value.value.apply (unit_eta (S.space source) point).symm).trans
    (reads.trans (congrArg target.value.apply (congrArg (fun arrow => (S.change arrow).apply point.1) over)))

def forget : Functor (category (rule before S profileMap)) before.models :=
  (SignatureNativePrefixGuardedEndpoints.forget (rule before S profileMap)).comp (SignatureNativePrefixUniverseModels.forget S)

def free : Functor before.models (category (rule before S profileMap)) where
  obj := freeAt before S profileMap
  map previous := lift before S profileMap _ previous
  map_id source := (lift_unique before S profileMap _ _ (Arrow.id (freeAt before S profileMap source)) rfl).symm
  map_comp {_a b c} first next :=
    (lift_unique before S profileMap (freeAt before S profileMap c) (before.models.thenDo first next)
      ((lift before S profileMap (freeAt before S profileMap b) first).thenMap (lift before S profileMap (freeAt before S profileMap c) next)) rfl).symm

/-- The hom comparison is natural over both earlier source maps and
    strict maps of the target pointed universe. -/
def adjunction : StrictAdjunction (free before S profileMap) (forget before S profileMap) where
  raise arrow := arrow.old.old
  lower previous := lift before S profileMap _ previous
  lower_raise arrow := (lift_unique before S profileMap _ _ arrow rfl).symm
  raise_lower _ := rfl
  pre first next := (lift_unique before S profileMap _ _ (((free before S profileMap).map first).thenMap (lift before S profileMap _ next)) rfl).symm
  post first next := (lift_unique before S profileMap _ _ ((lift before S profileMap _ first).thenMap next) rfl).symm

theorem forget_free : (free before S profileMap).comp (forget before S profileMap) = RoofNerves.Nerve.identity before.models := rfl

def initial {source : before.models.Obj} (old : Initial (D := before.models) source) :
    Initial (D := category (rule before S profileMap)) (freeAt before S profileMap source) where
  arrow target := lift before S profileMap target (old.arrow target.old.old)
  unique target candidate := lift_unique before S profileMap target _ candidate (old.unique target.old.old candidate.old.old)

/-- The earlier empty free universe cannot itself support a section at
    any inhabited generalized parameter of its original arity. -/
theorem empty_cannot_extend (source : before.models.Obj) {d : Nat} (point : (S.space source).At d) :
    ¬ ∃ candidate : Model (rule before S profileMap), candidate.old = SignatureNativePrefixUniverseInitiality.freeAt S source := by
  rintro ⟨⟨universeModel, value, _, _⟩, same⟩
  change universeModel = _ at same
  subst universeModel
  exact (value.apply point).2.elim

section Installed

open SignatureNativePrefixEndpointPathNames (ofExactPaths)
open SignatureNativePrefixGuardedEndpoints (TerminalFibres adjoin)

private def terminalFibres : TerminalFibres (rule before S profileMap) (before.adjoinUniverse S).terminal.obj :=
  TerminalFibres.ofInverse (rule before S profileMap) (before.adjoinUniverse S).terminal.obj
    (pointOfUnit (S.space before.terminal.obj)) rfl (Map.equal_of_apply_eq (unit_eta (S.space before.terminal.obj)))

/-- For a supported arity, the section rule extends the actual mixed
    prefix with its regular and marked matching cones and whole paths. -/
def install (supported : before.Supported S) : Prefix B :=
  adjoin (rule before S profileMap) (ofExactPaths (declared before S) (declared_paths before S)) (terminalFibres before S profileMap)
    (before.universe_weaken_supported supported) (declared_matching before S supported)

/-- The strict initial section model contracts every actual marked roof
    nerve at the installed prefix, in all simplex dimensions. -/
def roofContraction (supported : before.Supported S) {source : before.models.Obj}
    (old : Initial (D := before.models) source) (target : (install before S profileMap supported).models.Obj) :=
  nerveContraction (initial before S profileMap old) (install before S profileMap supported).Marked
    ((install before S profileMap supported).identityMarked (freeAt before S profileMap source)) target

end Installed

end Profile

private theorem face_extent_eq {K : Context.{u}} (first next : CofibrantParameterFace Cofibrations.original K)
    (same : @first.extent = @next.extent) : first = next := by
  cases first
  cases next
  cases same
  congr
  funext d e point sub
  exact Subsingleton.elim _ _

theorem face_eq_empty {K : Context.{u}} (original : CofibrantParameterFace Cofibrations.original K)
    (noProbe : ∀ {d} (point : K.At d), ¬ original.Holds point) : original = empty K := by
  apply face_extent_eq original (empty K)
  funext d point
  apply Extent.ext_holds
  intro e sub
  exact ⟨fun active => (noProbe (K.restrict point sub) ((original.restriction_holds point sub).mpr active)).elim,
    fun impossible => (Extent.empty_elim impossible).elim⟩

/-- Retag an original empty-face rule to the actual section rule. The
    boundary equality is forced because the common guard has no probes. -/
def originalParameter (original : Rule (declared before S) (motion before S))
    (input : original.input = argument before S) :
    Morphism (argument before S) (external (before.adjoinUniverse S).paths original.profile) :=
  input ▸ original.parameter

theorem original_rule (original : Rule (declared before S) (motion before S))
    (input : original.input = argument before S)
    (result : Eq.ndrec (motive := fun domain => Morphism domain (argument before S)) original.result input = Morphism.id _)
    (face : original.face = empty original.profile) :
    original = Profile.rule before S (originalParameter before S original input) := by
  rcases original with ⟨profile, originalInput, originalParameter, originalFace, originalResult, boundary, over⟩
  change originalInput = argument before S at input
  subst originalInput
  change originalFace = empty profile at face
  subst originalFace
  change originalResult = Morphism.id (argument before S) at result
  subst originalResult
  have value : boundary = (Profile.rule before S originalParameter).boundary :=
    Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim)
  cases value
  rfl

abbrev rule := Profile.rule before S (parameter before S)

abbrev freeAt (source : before.models.Obj) := Profile.freeAt before S (parameter before S) source

abbrev lift {source : before.models.Obj} (target : Model (rule before S))
    (previous : before.models.Hom source target.old.old) := Profile.lift before S (parameter before S) target previous

theorem lift_over {source : before.models.Obj} (target : Model (rule before S))
    (previous : before.models.Hom source target.old.old) : (lift before S target previous).old.old = previous := rfl

theorem lift_unique {source : before.models.Obj} (target : Model (rule before S))
    (previous : before.models.Hom source target.old.old) (candidate : Arrow (freeAt before S source) target)
    (over : candidate.old.old = previous) : candidate = lift before S target previous :=
  Profile.lift_unique before S (parameter before S) target previous candidate over

abbrev forget := Profile.forget before S (parameter before S)

abbrev free := Profile.free before S (parameter before S)

abbrev adjunction := Profile.adjunction before S (parameter before S)

theorem forget_free : (free before S).comp (forget before S) = RoofNerves.Nerve.identity before.models := rfl

abbrev initial {source : before.models.Obj} (old : Initial (D := before.models) source) :=
  Profile.initial before S (parameter before S) old

theorem empty_cannot_extend (source : before.models.Obj) {d : Nat} (point : (S.space source).At d) :
    ¬ ∃ candidate : Model (rule before S), candidate.old = SignatureNativePrefixUniverseInitiality.freeAt S source :=
  Profile.empty_cannot_extend before S (parameter before S) source point

abbrev install (supported : before.Supported S) := Profile.install before S (parameter before S) supported

abbrev roofContraction (supported : before.Supported S) {source : before.models.Obj}
    (old : Initial (D := before.models) source) (target : (install before S supported).models.Obj) :=
  Profile.roofContraction before S (parameter before S) supported old target


end
end NatCubical.Glue.Sections.SignatureNativePrefixPointedUniverseFree
