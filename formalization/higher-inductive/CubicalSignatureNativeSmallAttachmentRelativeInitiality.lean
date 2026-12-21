import CubicalSignatureNativeSmallAttachmentInitiality

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentRelativeInitiality

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked)
open SignatureNativeSmallAttachmentCompletion (candidate completionObject completionMap lift lift_comp retraction unit
  unit_natural unit_retraction candidateMap)
open SignatureNativeSmallAttachmentHomotopy (JoinedPaths pathModel endpointArrow endpointMarked constantArrow constant_endpoint)
open SignatureNativeSmallAttachmentInitiality (retraction_unit_paths lift_identity_paths)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedDerivedInitiality (Initial)
open GuardedCarrierReflection
open RoofLocalization (Functor Inverse)
open SignatureNativeRelativeKanSmallness (Small)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths} (attached : Attachment arity)
  (seed : P.models.Obj)

/-- Models are equipped with the actual map from the previous seed.
    Changing later data retains this chosen route from the seed. -/
structure Seeded where
  model : Model attached
  route : P.models.Hom seed model.old

variable {attached seed}

abbrev Move (X Y : Seeded attached seed) :=
  {f : Arrow X.model Y.model // P.models.thenDo X.route f.old = Y.route}

private def identity (X : Seeded attached seed) : Move X X := ⟨Arrow.id X.model, P.models.then_id _⟩

private def compose {X Y Z : Seeded attached seed} (f : Move X Y) (g : Move Y Z) : Move X Z :=
  ⟨f.val.thenDo g.val, (P.models.assoc X.route f.val.old g.val.old).symm.trans
    ((congrArg (fun map => P.models.thenDo map g.val.old) f.property).trans g.property)⟩

variable (attached seed)

def category : SortCategory where
  Obj := Seeded attached seed
  Hom := Move
  id := identity
  thenDo := compose
  id_then f := Subtype.ext ((SignatureNativeSmallAttachmentModels.category attached).id_then f.val)
  then_id f := Subtype.ext ((SignatureNativeSmallAttachmentModels.category attached).then_id f.val)
  assoc f g h := Subtype.ext ((SignatureNativeSmallAttachmentModels.category attached).assoc f.val g.val h.val)

abbrev mark {X Y : Seeded attached seed} (f : Move X Y) := Marked attached f.val
abbrev Localized := Localization.category (D := category attached seed) (mark attached seed)
abbrev includeMaps := Localization.includeMaps (D := category attached seed) (mark attached seed)

section Paths

variable {X Y : Seeded attached seed} {first next : Move X Y}
  (paths : JoinedPaths attached first.val next.val)

private abbrev pathAt (Y : Seeded attached seed) : Seeded attached seed := ⟨pathModel attached Y.model, Y.route⟩

private def evaluation (side : Bool) : Move (pathAt attached seed Y) Y :=
  ⟨endpointArrow attached Y.model side, P.models.then_id Y.route⟩

private def constant : Move Y (pathAt attached seed Y) := ⟨constantArrow attached Y.model, P.models.then_id Y.route⟩

include paths in
/-- A joined pair of strict paths keeps the selected seed triangle,
    so their equality already holds in the localization of this comma. -/
theorem join_localized : (includeMaps attached seed).map first = (includeMaps attached seed).map next := by
  let lower := evaluation attached seed (Y := Y) false
  let upper := evaluation attached seed (Y := Y) true
  let maps := includeMaps attached seed
  have same : maps.map upper = maps.map lower := (Localization.equal_of_marked_section
    (D := category attached seed) (fun {_ _} f => mark attached seed f)
    lower upper (constant attached seed (Y := Y)) (endpointMarked attached Y.model false)
    (Subtype.ext (constant_endpoint attached Y.model false)) (Subtype.ext (constant_endpoint attached Y.model true))).symm
  let firstPath : Move X (pathAt attached seed Y) := ⟨paths.firstPath,
    (congrArg (P.models.thenDo X.route) paths.firstOld).trans first.property⟩
  let nextPath : Move X (pathAt attached seed Y) := ⟨paths.nextPath,
    (congrArg (P.models.thenDo X.route) paths.nextOld).trans next.property⟩
  have evaluate (arrow : Move X (pathAt attached seed Y)) : maps.map (compose arrow upper) = maps.map (compose arrow lower) :=
    (maps.map_comp _ _).trans ((congrArg ((Localized attached seed).thenDo (maps.map arrow)) same).trans (maps.map_comp _ _).symm)
  exact (congrArg maps.map (Subtype.ext paths.firstUpper).symm).trans
    ((evaluate firstPath).trans ((congrArg maps.map (Subtype.ext paths.sameLower)).trans
      ((evaluate nextPath).symm.trans (congrArg maps.map (Subtype.ext paths.nextUpper)))))

end Paths

variable (base : ∀ X : P.models.Obj, Small.{u} (arity.space X))

private abbrev complete (X : Seeded attached seed) : Seeded attached seed := ⟨completionObject base X.model, X.route⟩

private def completeArrow {X Y : Seeded attached seed} (f : Move X Y) :
    Move (complete attached seed base X) (complete attached seed base Y) := ⟨completionMap base f.val, f.property⟩

def completion : Functor (category attached seed) (category attached seed) where
  obj := complete attached seed base
  map := completeArrow attached seed base
  map_id X := Subtype.ext ((SignatureNativeSmallAttachmentCompletion.completion base).map_id X.model)
  map_comp f g := Subtype.ext ((SignatureNativeSmallAttachmentCompletion.completion base).map_comp f.val g.val)

private def seededUnit (X : Seeded attached seed) : Move X (complete attached seed base X) :=
  ⟨unit base X.model, P.models.then_id X.route⟩

private def seededRetraction (X : Seeded attached seed) : Move (complete attached seed base X) X :=
  ⟨retraction base X.model, P.models.then_id X.route⟩

def unitInverse (X : Seeded attached seed) : Inverse ((includeMaps attached seed).map (seededUnit attached seed base X)) :=
  let Q := includeMaps attached seed
  ⟨Q.map (seededRetraction attached seed base X),
    (Q.map_comp _ _).symm.trans ((congrArg Q.map (Subtype.ext (unit_retraction base X.model))).trans (Q.map_id X)),
    (Q.map_comp _ _).symm.trans ((join_localized attached seed
      (first := compose (seededRetraction attached seed base X) (seededUnit attached seed base X))
      (next := identity (complete attached seed base X)) (retraction_unit_paths attached base X.model)).trans (Q.map_id _))⟩

variable (small : Small.{u} (attached.total seed))

def free : Seeded attached seed := ⟨candidate base small, P.models.id seed⟩

def freeLift (X : Seeded attached seed) : Move (free attached seed base small) (complete attached seed base X) :=
  ⟨lift base small X.route, P.models.id_then X.route⟩

theorem freeLift_natural {X Y : Seeded attached seed} (f : Move X Y) :
    compose (freeLift attached seed base small X) (completeArrow attached seed base f) = freeLift attached seed base small Y :=
  Subtype.ext ((lift_comp base small X.route f.val).trans (congrArg (lift base small (Y := Y.model)) f.property))

/-- For an arbitrary earlier seed, the completed constructor object is
    initial in the localization of models under the specified old map. -/
def localizedInitial : Initial (D := Localized attached seed) (free attached seed base small) :=
  Localization.initialOfReplacement (D := category attached seed) (fun {_ _} f => mark attached seed f) (completion attached seed base)
    (seededUnit attached seed base) (freeLift attached seed base small) (unitInverse attached seed base)
    (fun f => Subtype.ext (unit_natural base f.val)) (freeLift_natural attached seed base small)
    (join_localized attached seed (first := freeLift attached seed base small (free attached seed base small))
      (next := seededUnit attached seed base (free attached seed base small)) (lift_identity_paths attached base small))

section ChangeSeed

variable {next : P.models.Obj} (earlier : P.models.Hom seed next)

/-- Change the specified earlier seed by precomposing its route. The
    underlying strict model arrows and their marking are preserved. -/
def changeRoute : Functor (category attached next) (category attached seed) where
  obj X := ⟨X.model, P.models.thenDo earlier X.route⟩
  map {X _} f := ⟨f.val, (P.models.assoc earlier X.route f.val.old).trans
    (congrArg (P.models.thenDo earlier) f.property)⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

theorem changeRoute_mark {X Y : Seeded attached next} (f : Move X Y) :
    mark attached seed ((changeRoute attached seed earlier).map f) ↔ mark attached next f := Iff.rfl

def localizedChangeRoute : Functor (Localized attached next) (Localized attached seed) :=
  Localization.descend (D := category attached next) (fun {_ _} f => mark attached next f)
    ((changeRoute attached seed earlier).comp (includeMaps attached seed))
    (fun f proof => Localization.inverts (D := category attached seed) (fun {_ _} f => mark attached seed f)
      ((changeRoute attached seed earlier).map f) ((changeRoute_mark attached seed earlier f).2 proof))

variable (nextSmall : Small.{u} (attached.total next))

/-- Compare the relative free object to the one over the later seed
    with the original prescribed route precomposed. -/
def freeForward : Move (free attached seed base small)
    ((changeRoute attached seed earlier).obj (free attached next base nextSmall)) :=
  ⟨candidateMap base small nextSmall earlier, (P.models.id_then earlier).trans (P.models.then_id earlier).symm⟩

theorem freeForward_unique
    (other : (Localized attached seed).Hom (free attached seed base small)
      ((changeRoute attached seed earlier).obj (free attached next base nextSmall))) :
    other = (includeMaps attached seed).map (freeForward attached seed base small earlier nextSmall) :=
  let universal := localizedInitial attached seed base small
  (universal.unique _ other).trans
    (universal.unique _ ((includeMaps attached seed).map (freeForward attached seed base small earlier nextSmall))).symm

end ChangeSeed

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentRelativeInitiality
