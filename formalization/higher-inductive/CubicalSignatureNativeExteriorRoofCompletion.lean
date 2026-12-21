import CubicalSignatureNativeRoofExteriorProfiles
import CubicalSignatureNativeRelativeKanSeedContraction
import CubicalSignatureNativeCheckedTorusShapeKanBridge
import CubicalSignatureComposedKanPreservation

namespace NatCubical.Glue.Sections.SignatureNativeExteriorRoofCompletion

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixRelativeMapSpaces (Product snd tensor)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector (Marks pairChange)
open SignatureNativeRoofExteriorProfiles (Profile index request category)
open SignatureNativeSmallKanDisplay (encode decode encode_decode decode_encode decode_preserves)
open SignatureNativeCheckedTorusShapeKanBridge (nameModel nameArrow nameArrow_preserves nameArrow_marked rawMatch)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeKanLeftLifting (Lifts)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open BrownDenominators (UniformFillers)
open DependentSum (composedKan projectsFirst_preserves)
open CubicalMaps (Iso)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}

/-- Complete a named roof relative to its entire exterior request. The
    seed map is a literal left-lifting map and retains both legs. -/
structure Completion (roof : (category arity cell X Y).Obj) where
  total : Context.{u}
  over : Map total (Profile arity cell roof)
  kan : Kan Cofibrations.original over
  small : Small.{u} total
  insert : Map roof.apex.total total
  reads : insert.thenMap over = request arity cell roof
  lifts : Lifts insert

variable {roof : (category arity cell X Y).Obj} (done : Completion arity cell roof)

abbrev projection := done.over.thenMap (index arity cell roof)

abbrev chosen : Kan Cofibrations.original (projection arity cell done) :=
  composedKan (SignatureNativeRoofExteriorProfiles.kan arity cell roof) done.kan

private def swap {A B : Context.{u}} : Map (Product A B) (Product B A) := ⟨Prod.swap, fun _ _ => rfl⟩

abbrev name : FamilyMap (snd cell (arity.space roof.apex.old)) (projection arity cell done) (Map.identityMap _) where
  value := (swap.thenMap roof.apex.name.value).thenMap done.insert
  over point :=
    (congrArg (index arity cell roof).apply (congrArg
      (fun map : Map roof.apex.total (Profile arity cell roof) => map.apply (roof.apex.name.value.apply point.swap))
      done.reads)).trans (roof.apex.name.over point.swap)

abbrev model := nameModel arity cell roof.apex.old (projection arity cell done) done.small (chosen arity cell done)
  (name arity cell done)

private abbrev rawLeft : FamilyMap (projection arity cell done) X.project (arity.change roof.left.old) :=
  (⟨done.over, fun _ => rfl⟩ : FamilyMap (projection arity cell done) (index arity cell roof)
    (Map.identityMap _)).thenFamily (SignatureNativeRoofExteriorProfiles.left arity cell roof)

private abbrev rawRight : FamilyMap (projection arity cell done) Y.project (arity.change roof.right.old) :=
  (⟨done.over, fun _ => rfl⟩ : FamilyMap (projection arity cell done) (index arity cell roof)
    (Map.identityMap _)).thenFamily (SignatureNativeRoofExteriorProfiles.right arity cell roof)

private theorem left_reads :
    (name arity cell done).value.thenMap (rawLeft arity cell done).value =
      (tensor (Map.identityMap cell) (arity.change roof.left.old)).thenMap (swap.thenMap X.name.value) :=
  (congrArg (fun map => (((swap (A := cell)).thenMap roof.apex.name.value).thenMap map).thenMap
    (SignatureNativeRoofExteriorProfiles.left arity cell roof).value) done.reads).trans
    (congrArg swap.thenMap roof.left.reads)

private theorem right_reads :
    (name arity cell done).value.thenMap (rawRight arity cell done).value =
      (tensor (Map.identityMap cell) (arity.change roof.right.old)).thenMap (swap.thenMap Y.name.value) :=
  (congrArg (fun map => (((swap (A := cell)).thenMap roof.apex.name.value).thenMap map).thenMap
    (SignatureNativeRoofExteriorProfiles.right arity cell roof).value) done.reads).trans
    (congrArg swap.thenMap roof.right.reads)

def left : Arrow (model arity cell done) X :=
  nameArrow arity cell roof.apex.old (projection arity cell done) done.small (chosen arity cell done)
    (name arity cell done) roof.left.old (rawLeft arity cell done) (left_reads arity cell done)

def right : Arrow (model arity cell done) Y :=
  nameArrow arity cell roof.apex.old (projection arity cell done) done.small (chosen arity cell done)
    (name arity cell done) roof.right.old (rawRight arity cell done) (right_reads arity cell done)

theorem left_preserves :
    (left arity cell done).display.value.Preserves (model arity cell done).family.kan X.family.kan :=
  nameArrow_preserves arity cell roof.apex.old (projection arity cell done) done.small (chosen arity cell done)
    (name arity cell done) roof.left.old (rawLeft arity cell done) (left_reads arity cell done)
    (FamilyMap.Preserves.thenFamily (projectsFirst_preserves (SignatureNativeRoofExteriorProfiles.kan arity cell roof) done.kan)
      (SignatureNativeRoofExteriorProfiles.left_preserves arity cell roof))

theorem right_preserves :
    (right arity cell done).display.value.Preserves (model arity cell done).family.kan Y.family.kan :=
  nameArrow_preserves arity cell roof.apex.old (projection arity cell done) done.small (chosen arity cell done)
    (name arity cell done) roof.right.old (rawRight arity cell done) (right_reads arity cell done)
    (FamilyMap.Preserves.thenFamily (projectsFirst_preserves (SignatureNativeRoofExteriorProfiles.kan arity cell roof) done.kan)
      (SignatureNativeRoofExteriorProfiles.right_preserves arity cell roof))

private theorem left_matching :
    rawMatch arity cell roof.apex.old (projection arity cell done) roof.left.old (rawLeft arity cell done) =
      done.over.thenMap (SignatureNativeRoofExteriorProfiles.leftRequest arity cell roof) := rfl

private theorem right_matching :
    rawMatch arity cell roof.apex.old (projection arity cell done) roof.right.old (rawRight arity cell done) =
      done.over.thenMap (SignatureNativeRoofExteriorProfiles.rightRequest arity cell roof) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext rfl (done.over.apply point).property)

theorem left_marked : Marked (attachment arity cell) (left arity cell done) := by
  let matchMap := done.over.thenMap (SignatureNativeRoofExteriorProfiles.leftRequest arity cell roof)
  let lift := SignatureNativeRelativeKanSeedContraction.uniform done.insert matchMap done.lifts
    (composedKan (SignatureNativeRoofExteriorProfiles.leftRequestKan arity cell roof) done.kan)
    (((congrArg (fun map => map.thenMap (SignatureNativeRoofExteriorProfiles.leftRequest arity cell roof)) done.reads).trans
      (SignatureNativeRoofExteriorProfiles.leftRequest_reads arity cell roof)).symm ▸ Classical.choice roof.cover.2)
  exact nameArrow_marked arity cell roof.apex.old (projection arity cell done) done.small (chosen arity cell done)
    (name arity cell done) roof.left.old (rawLeft arity cell done) (left_reads arity cell done) roof.cover.1
    ((left_matching arity cell done).symm ▸ lift)

theorem right_marked (marked : Marked (attachment arity cell) roof.right) :
    Marked (attachment arity cell) (right arity cell done) := by
  let matchMap := done.over.thenMap (SignatureNativeRoofExteriorProfiles.rightRequest arity cell roof)
  let lift := SignatureNativeRelativeKanSeedContraction.uniform done.insert matchMap done.lifts
    (composedKan (SignatureNativeRoofExteriorProfiles.rightRequestKan arity cell roof) done.kan)
    (((congrArg (fun map => map.thenMap (SignatureNativeRoofExteriorProfiles.rightRequest arity cell roof)) done.reads).trans
      (SignatureNativeRoofExteriorProfiles.rightRequest_reads arity cell roof)).symm ▸ Classical.choice marked.2)
  exact nameArrow_marked arity cell roof.apex.old (projection arity cell done) done.small (chosen arity cell done)
    (name arity cell done) roof.right.old (rawRight arity cell done) (right_reads arity cell done) marked.1
    ((right_matching arity cell done).symm ▸ lift)

/-- The original two exterior objects remain literally unchanged. -/
def completed : (category arity cell X Y).Obj :=
  ⟨model arity cell done, left arity cell done, right arity cell done, left_marked arity cell done⟩

private abbrev encodeAt := encode (projection arity cell done) done.small
private abbrev decodeAt := decode (projection arity cell done) done.small

/-- The original whole named apex sits in the replacement over the
    original earlier object. -/
def unit : Arrow roof.apex (model arity cell done) where
  display := ⟨P.models.id roof.apex.old, ⟨done.insert.thenMap (encodeAt arity cell done).value, fun point =>
    ((congrArg (index arity cell roof).apply
      (congrArg (fun map : Map roof.apex.total (Profile arity cell roof) => map.apply point) done.reads))).trans
        (congrArg (fun map => map.apply (roof.apex.project.apply point)) (arity.change_id roof.apex.old)).symm⟩⟩
  reads := (congrArg (fun map => map.thenMap (model arity cell done).name.value)
    ((attachment arity cell).map_id roof.apex.old)).symm

private theorem unit_decode :
    (unit arity cell done).value.thenMap (decodeAt arity cell done).value = done.insert :=
  congrArg done.insert.thenMap (encode_decode (projection arity cell done) done.small)

theorem unit_left : (unit arity cell done).thenDo (left arity cell done) = roof.left :=
  Arrow.ext (P.models.id_then _) ((congrArg (fun map => map.thenMap (rawLeft arity cell done).value)
    (unit_decode arity cell done)).trans
      (congrArg (fun map => map.thenMap (SignatureNativeRoofExteriorProfiles.left arity cell roof).value) done.reads))

theorem unit_right : (unit arity cell done).thenDo (right arity cell done) = roof.right :=
  Arrow.ext (P.models.id_then _) ((congrArg (fun map => map.thenMap (rawRight arity cell done).value)
    (unit_decode arity cell done)).trans
      (congrArg (fun map => map.thenMap (SignatureNativeRoofExteriorProfiles.right arity cell roof).value) done.reads))

/-- The unit is an actual refinement over the two fixed exterior legs. -/
def refinement : Cocycle.Refinement (@Marks K P arity cell) roof (completed arity cell done) :=
  ⟨unit arity cell done, unit_left arity cell done, unit_right arity cell done⟩

section Maps

variable {target : (category arity cell X Y).Obj} (next : Completion arity cell target)
  (edge : Cocycle.Refinement (@Marks K P arity cell) roof target)

/-- A relative comparison of two completions over the actual pair of
    exterior legs and the strict original seed. -/
structure Move where
  value : Map done.total next.total
  pair : value.thenMap next.over = done.over.thenMap (SignatureNativeRoofExteriorProfiles.move arity cell edge)
  seed : done.insert.thenMap value = edge.value.value.thenMap next.insert

variable (f : Move arity cell done next edge)

def profileFamily : FamilyMap done.over next.over (SignatureNativeRoofExteriorProfiles.move arity cell edge) where
  value := f.value
  over point := congrArg (fun map : Map done.total (Profile arity cell target) => map.apply point) f.pair

private abbrev rawMove : FamilyMap (projection arity cell done) (projection arity cell next)
    (arity.change edge.value.old) :=
  SignatureComposedKanPreservation.map (pairChange arity cell roof target edge) (profileFamily arity cell done next edge f)

private abbrev comparisonMap :=
  (decodeAt arity cell done).thenFamily ((rawMove arity cell done next edge f).thenFamily (encodeAt arity cell next))

def arrow : Arrow (model arity cell done) (model arity cell next) where
  display := ⟨edge.value.old, comparisonMap arity cell done next edge f⟩
  reads := by
    have rawName := congrArg (fun map =>
      ((swap.thenMap (swap.thenMap roof.apex.name.value)).thenMap map).thenMap (encodeAt arity cell next).value) f.seed
    have leg := congrArg (fun map => map.thenMap (next.insert.thenMap (encodeAt arity cell next).value)) edge.value.reads
    exact (congrArg (fun map => (((swap.thenMap (swap.thenMap roof.apex.name.value)).thenMap done.insert).thenMap
      map).thenMap (f.value.thenMap (encodeAt arity cell next).value))
      (encode_decode (projection arity cell done) done.small)).trans (rawName.trans leg)

private theorem arrow_decode :
    (arrow arity cell done next edge f).value.thenMap (decodeAt arity cell next).value =
      (decodeAt arity cell done).value.thenMap f.value :=
  congrArg (fun map => ((decodeAt arity cell done).value.thenMap f.value).thenMap map)
    (encode_decode (projection arity cell next) next.small)

theorem arrow_left :
    (arrow arity cell done next edge f).thenDo (left arity cell next) = left arity cell done :=
  Arrow.ext (congrArg (fun (value : Arrow roof.apex X) => value.old) edge.left) (by
    have through := congrArg (fun map => map.thenMap (rawLeft arity cell next).value)
      (arrow_decode arity cell done next edge f)
    have profiles := congrArg (fun map => ((decodeAt arity cell done).value.thenMap map).thenMap
      (SignatureNativeRoofExteriorProfiles.left arity cell target).value) f.pair
    exact through.trans profiles)

theorem arrow_right :
    (arrow arity cell done next edge f).thenDo (right arity cell next) = right arity cell done :=
  Arrow.ext (congrArg (fun (value : Arrow roof.apex Y) => value.old) edge.right) (by
    have through := congrArg (fun map => map.thenMap (rawRight arity cell next).value)
      (arrow_decode arity cell done next edge f)
    have profiles := congrArg (fun map => ((decodeAt arity cell done).value.thenMap map).thenMap
      (SignatureNativeRoofExteriorProfiles.right arity cell target).value) f.pair
    exact through.trans profiles)

def map : Cocycle.Refinement (@Marks K P arity cell) (completed arity cell done) (completed arity cell next) :=
  ⟨arrow arity cell done next edge f, arrow_left arity cell done next edge f, arrow_right arity cell done next edge f⟩

theorem unit_natural :
    (unit arity cell done).thenDo (arrow arity cell done next edge f) = edge.value.thenDo (unit arity cell next) :=
  Arrow.ext ((P.models.id_then _).trans (P.models.then_id _).symm)
    ((congrArg (fun map => map.thenMap (f.value.thenMap (encodeAt arity cell next).value))
      (unit_decode arity cell done)).trans (congrArg (fun map => map.thenMap (encodeAt arity cell next).value) f.seed))

/-- A coherent operation on the raw relative completion stays
    coherent over both exterior legs and after small reification. -/
theorem arrow_preserves (keeps : (profileFamily arity cell done next edge f).Preserves done.kan next.kan) :
    (arrow arity cell done next edge f).display.value.Preserves
      (model arity cell done).family.kan (model arity cell next).family.kan :=
  FamilyMap.Preserves.thenFamily (decode_preserves (projection arity cell done) done.small (chosen arity cell done))
    (FamilyMap.Preserves.thenFamily
      (SignatureComposedKanPreservation.preserves (pairChange arity cell roof target edge)
        (profileFamily arity cell done next edge f) (SignatureNativeRoofExteriorProfiles.kan arity cell roof)
        (SignatureNativeRoofExteriorProfiles.kan arity cell target)
        (SignatureNativeRoofExteriorProfiles.move_preserves arity cell edge) done.kan next.kan keeps)
      (SignatureNativeSmallKanDisplay.encode_preserves (projection arity cell next) next.small (chosen arity cell next)))

end Maps

section Functorial

private abbrev RoofCat := category arity cell X Y

theorem map_id (f : Move arity cell done done ((RoofCat arity cell).id roof))
    (identity : f.value = Map.identityMap _) :
    map arity cell done done ((RoofCat arity cell).id roof) f =
      (RoofCat arity cell).id (completed arity cell done) := by
  apply Cocycle.Refinement.ext (@Marks K P arity cell)
  refine Arrow.ext (first := (map arity cell done done ((RoofCat arity cell).id roof) f).value)
    (next := ((RoofCat arity cell).id (completed arity cell done)).value) rfl ?_
  exact (congrArg (fun value => ((decodeAt arity cell done).value.thenMap value).thenMap (encodeAt arity cell done).value)
    identity).trans (decode_encode (projection arity cell done) done.small)

variable {mid last : (RoofCat arity cell).Obj} (next : Completion arity cell mid) (final : Completion arity cell last)
  (first : (RoofCat arity cell).Hom roof mid) (second : (RoofCat arity cell).Hom mid last)
  (f : Move arity cell done next first) (g : Move arity cell next final second)
  (overall : Move arity cell done final ((RoofCat arity cell).thenDo first second))

theorem map_comp (composes : overall.value = f.value.thenMap g.value) :
    map arity cell done final ((RoofCat arity cell).thenDo first second) overall =
      (RoofCat arity cell).thenDo (map arity cell done next first f) (map arity cell next final second g) := by
  apply Cocycle.Refinement.ext (@Marks K P arity cell)
  refine Arrow.ext
    (first := (map arity cell done final ((RoofCat arity cell).thenDo first second) overall).value)
    (next := ((RoofCat arity cell).thenDo (map arity cell done next first f) (map arity cell next final second g)).value)
    rfl ?_
  let decodeFirst := (decodeAt arity cell done).value
  let encoded := (encodeAt arity cell final).value
  let start := decodeFirst.thenMap f.value
  let finish := g.value.thenMap encoded
  exact (congrArg (fun value => (decodeFirst.thenMap value).thenMap encoded) composes).trans
    ((congrArg (fun value => (start.thenMap value).thenMap finish)
      (encode_decode (projection arity cell next) next.small)).symm)

end Functorial

end
end NatCubical.Glue.Sections.SignatureNativeExteriorRoofCompletion
