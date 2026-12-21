import CubicalSignatureNativeSmallAttachmentCompletion
import CubicalSignatureGuardedDerivedInitiality
import CubicalSignatureCocycleNerveInitiality

namespace NatCubical.Glue.Sections.SignatureNativeAttachmentChosenRoofs

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked)
open SignatureNativeSmallAttachmentCompletion (candidate raw)
open SignatureNativePrefixRecursiveCellTower (Object Move Algebra Preserves)
open SignatureNativeRelativeKanBoxSignature (signature)
open SignatureNativeRelativeKanBoxAlgebras (algebra kan readChoices fromKan original_compose)
open SignatureNativeRelativeKanCompletion (free seedUnit lift lift_preserves lift_seed lift_unique)
open SignatureNativeRelativeKanSmallness (Small realization nativeChart nativeChart_over nativeSeedUnit_reads nativeReading nativeReading_preserves)
open SignatureNativePrefixUniverseMatchingComposition (identityUniform)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open RoofLocalization (Functor Transformation)
open OperationalHypercovers (Cocycle)
open RoofNerves
open GuardedDerivedInitiality (Initial nerveContraction constantCocycle contractCocycles)
open SignatureGraphRoofPostcomparison (render)

universe u v w

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths} (attached : Attachment arity) (old : P.models.Obj)

/-- The actual small attachment display with chosen whole fillings
    read through an exact chart over the same old model. -/
structure Chosen where
  family : Fibrant.{u+1,u} (arity.space old)
  name : FamilyMap (attached.project old) family.family.projection (Map.identityMap _)
  algebra : Algebra (signature (arity.space old))
  chart : Iso family.family.total algebra.carrier.total
  over : chart.forward.thenMap algebra.carrier.project = family.family.projection
  keepsKan : (show FamilyMap family.family.projection algebra.carrier.project (Map.identityMap _) from
    ⟨chart.forward, fun point => congrArg (fun map => map.apply point) over⟩).Preserves family.kan (kan (readChoices algebra))

namespace Chosen

variable {attached old} (chosen : Chosen attached old)

def native : Model attached := ⟨⟨old, chosen.family⟩, chosen.name⟩

def seed : Move (raw attached old).carrier chosen.algebra.carrier :=
  ⟨chosen.name.value.thenMap chosen.chart.forward,
    (congrArg chosen.name.value.thenMap chosen.over).trans (Map.equal_of_apply_eq chosen.name.over)⟩

theorem inverse_over : chosen.chart.backward.thenMap chosen.family.family.projection = chosen.algebra.carrier.project :=
  Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.apply (chosen.chart.backward.apply point)) chosen.over).symm.trans
      (congrArg chosen.algebra.carrier.project.apply (chosen.chart.forward_backward point))

/-- Any native target at this old model can read its existing CCHM
    composition as chosen whole fills on the same underlying display. -/
def ofDisplay (family : Fibrant.{u+1,u} (arity.space old))
    (name : FamilyMap (attached.project old) family.family.projection (Map.identityMap _)) : Chosen attached old where
  family := family
  name := name
  algebra := SignatureNativeRelativeKanBoxAlgebras.algebra
    (fromKan (X := ⟨family.family.total, family.family.projection⟩) family.kan)
  chart := ⟨Map.identityMap _, Map.identityMap _, fun _ => rfl, fun _ => rfl⟩
  over := rfl
  keepsKan := by
    intro d box allowed
    let chosen := fromKan (X := ⟨family.family.total, family.family.projection⟩) family.kan
    let chosenKan := kan (readChoices (SignatureNativeRelativeKanBoxAlgebras.algebra chosen))
    change family.kan.compose box allowed = chosenKan.compose ((FamilyMap.identityFamily _).mapBox box) allowed
    exact (original_compose (X := ⟨family.family.total, family.family.projection⟩) family.kan box allowed).symm.trans
      (chosenKan.compose_equal (FamilyMap.mapBox_identity box).symm allowed allowed)

end Chosen

variable {attached old}

/-- A strict map of these replacements preserves the whole selected
    fillings as well as the original name. -/
structure Hom (first next : Chosen attached old) where
  map : Move first.algebra.carrier next.algebra.carrier
  chosen : Preserves (signature (arity.space old)) first.algebra next.algebra map
  reads : first.seed.val.thenMap map.val = next.seed.val

namespace Hom

variable {first next last : Chosen attached old}

theorem ext {f g : Hom first next} (same : f.map = g.map) : f = g := by
  cases f
  cases g
  cases same
  rfl

def identity (model : Chosen attached old) : Hom model model where
  map := Move.id model.algebra.carrier
  chosen := by
    let theory := signature (arity.space old)
    change model.algebra.operation.val = (theory.input.map (Move.id model.algebra.carrier)).val.thenMap model.algebra.operation.val
    exact (congrArg (fun (map : Move (theory.input.obj model.algebra.carrier) _) => map.val.thenMap model.algebra.operation.val)
      (theory.input.map_id model.algebra.carrier)).symm
  reads := rfl

def thenDo (firstMove : Hom first next) (nextMove : Hom next last) : Hom first last where
  map := firstMove.map.thenDo nextMove.map
  chosen := by
    let theory := signature (arity.space old)
    change (first.algebra.operation.val.thenMap firstMove.map.val).thenMap nextMove.map.val =
      (theory.input.map (firstMove.map.thenDo nextMove.map)).val.thenMap last.algebra.operation.val
    exact (congrArg (fun map => map.thenMap nextMove.map.val) firstMove.chosen).trans
      ((congrArg (theory.input.map firstMove.map).val.thenMap nextMove.chosen).trans
        (congrArg (fun (map : Move (theory.input.obj first.algebra.carrier) _) => map.val.thenMap last.algebra.operation.val)
          (theory.input.map_comp firstMove.map nextMove.map)).symm)
  reads := (congrArg (fun map => map.thenMap nextMove.map.val) firstMove.reads).trans nextMove.reads

def native (move : Hom first next) : Arrow first.native next.native where
  display := ⟨P.models.id old,
    ⟨first.chart.forward.thenMap (move.map.val.thenMap next.chart.backward), fun point =>
      (congrArg (fun map => map.apply (move.map.val.apply (first.chart.forward.apply point))) next.inverse_over).trans
        ((congrArg (fun map => map.apply (first.chart.forward.apply point)) move.map.property).trans
          ((congrArg (fun map => map.apply point) first.over).trans
            (congrArg (fun map => map.apply (first.family.family.projection.apply point)) (arity.change_id old)).symm))⟩⟩
  reads :=
    (congrArg (fun map => map.thenMap next.chart.backward) move.reads).trans
      ((Map.equal_of_apply_eq fun point => next.chart.backward_forward (next.name.value.apply point)).trans
        (congrArg (fun map => map.thenMap next.name.value) (attached.map_id old)).symm)

theorem native_comp (f : Hom first next) (g : Hom next last) : (f.thenDo g).native = f.native.thenDo g.native :=
  Arrow.ext (P.models.id_then _).symm (Map.equal_of_apply_eq fun point =>
    congrArg (fun value => last.chart.backward.apply (g.map.val.apply value))
      (next.chart.forward_backward (f.map.val.apply (first.chart.forward.apply point))).symm)

end Hom

variable (attached old)

def category : SortCategory where
  Obj := Chosen attached old
  Hom := Hom
  id := Hom.identity
  thenDo := Hom.thenDo
  id_then _ := Hom.ext rfl
  then_id _ := Hom.ext rfl
  assoc _ _ _ := Hom.ext rfl

def forget : Functor (category attached old) (SignatureNativeSmallAttachmentModels.category attached) where
  obj := Chosen.native
  map := Hom.native
  map_id X := Arrow.ext rfl (Map.equal_of_apply_eq X.chart.backward_forward)
  map_comp := Hom.native_comp

abbrev Mark {X Y : Chosen attached old} (move : Hom X Y) := Marked attached move.native

theorem markIdentity (X : Chosen attached old) : Mark attached old (Hom.identity X) := by
  have reads : (Hom.identity X).native = Arrow.id X.native := (forget attached old).map_id X
  change Marked attached (Hom.identity X).native
  exact reads.symm ▸ (show Marked attached (Arrow.id X.native) from ⟨P.identityMarked old, ⟨identityUniform X.native.display⟩⟩)

variable (base : ∀ X : P.models.Obj, Small.{u} (arity.space X)) (small : Small.{u} (attached.total old))

private theorem retagPreserves {S T A D : Context.{u}} {left : Map S A} {right : Map T D}
    {f g : Map A D} (same : f = g) (named : FamilyMap left right f)
    {first : Kan Cofibrations.original left} {next : Kan Cofibrations.original right} (keeps : named.Preserves first next) :
    (show FamilyMap left right g from same ▸ named).Preserves first next := by
  cases same
  exact keeps

private theorem retagValue {S T A D : Context.{u}} {left : Map S A} {right : Map T D}
    {f g : Map A D} (same : f = g) (named : FamilyMap left right f) :
    (show FamilyMap left right g from same ▸ named).value = named.value := by
  cases same
  rfl

/-- The actual native candidate is the free chosen replacement with the
    chart from its original reification. -/
def center : Chosen attached old where
  family := (candidate base small).family
  name := (candidate base small).name
  algebra := free (raw attached old).carrier
  chart := nativeChart (raw attached old).carrier (base old) small
  over := nativeChart_over (raw attached old).carrier (base old) small
  keepsKan := by
    let original := (raw attached old).carrier
    let clock := realization (base old)
    let named := nativeReading original (base old) small
    have same : clock.forward.thenMap clock.backward = Map.identityMap _ := Map.equal_of_apply_eq clock.backward_forward
    let normalized : FamilyMap (candidate base small).project (free original).carrier.project (Map.identityMap _) := same ▸ named
    have keeps : normalized.Preserves (candidate base small).family.kan (kan (readChoices (free original))) :=
      retagPreserves same named (fun {d} box allowed => @nativeReading_preserves _ original (base old) small d box allowed)
    let actual : FamilyMap (candidate base small).project (free original).carrier.project (Map.identityMap _) :=
      ⟨(nativeChart original (base old) small).forward, fun point => congrArg (fun map => map.apply point) (nativeChart_over original (base old) small)⟩
    have maps : normalized = actual :=
      FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) (retagValue same named)
    intro d box allowed
    let upper := (candidate base small).family.kan.compose box allowed
    let completionKan := kan (readChoices (free original))
    exact (congrArg (fun map => map.value.apply upper) maps).symm.trans
      ((@keeps d box allowed).trans (congrArg (fun map => completionKan.compose (map.mapBox box) allowed) maps))

theorem center_native : (center attached old base small).native = candidate base small := rfl

private theorem center_seed : (center attached old base small).seed = seedUnit (raw attached old).carrier :=
  Subtype.ext (nativeSeedUnit_reads (raw attached old).carrier (base old) small)

def initial : Initial (D := category attached old) (center attached old base small) where
  arrow target :=
    ⟨lift (raw attached old).carrier target.seed, lift_preserves (raw attached old).carrier target.seed,
      (congrArg (fun name => name.val.thenMap (lift (raw attached old).carrier target.seed).val)
        (center_seed attached old base small)).trans (lift_seed (raw attached old).carrier target.seed)⟩
  unique target next := Hom.ext (lift_unique (raw attached old).carrier target.seed next.map next.chosen
    ((congrArg (fun name => name.val.thenMap next.map.val) (center_seed attached old base small).symm).trans next.reads))

/-- The marked roofs of strict chosen replacements genuinely contract
    through all simplicial degrees, with the original native marks. -/
def contract (target : Chosen attached old) :=
  nerveContraction (initial attached old base small) (Mark attached old)
    (markIdentity attached old (center attached old base small)) target

abbrev ChosenRoofs (first next : Chosen attached old) :=
  Cocycle.category (D := category attached old) (Mark attached old) first next

abbrev NativeRoofs (first next : Chosen attached old) :=
  Cocycle.category (D := SignatureNativeSmallAttachmentModels.category attached) (Marked attached) first.native next.native

/-- Every marked roof and strict refinement of the replacement category
    is sent to a literal roof and strict refinement of the native models. -/
def forgetRoofs (first next : Chosen attached old) : Functor (ChosenRoofs attached old first next) (NativeRoofs attached old first next) :=
  render (forget attached old) (Mark attached old) (Marked attached) (fun _ mark => mark) first next

/-- A marked interpretation of the chosen replacements carries their
    whole roof contraction to the interpreted native model category. -/
def contractThrough {C : SortCategory.{v,w}} (view : Functor (category attached old) C)
    (marks : ∀ {X Y}, C.Hom X Y → Prop)
    (keeps : ∀ {X Y : Chosen attached old} (move : Hom X Y), Mark attached old move → marks (view.map move))
    (target : Chosen attached old) :=
  let source := center attached old base small
  let native := render view (Mark attached old) marks keeps source target
  let point := initial attached old base small
  let identity := markIdentity attached old source
  let original := contractCocycles point (Mark attached old) identity target
  let change : Transformation ((constantCocycle point (Mark attached old) identity target).comp native)
      ((Nerve.identity (ChosenRoofs attached old source target)).comp native) :=
    { component := fun roof => native.map (original.component roof)
      natural edge := (native.map_comp _ _).symm.trans
        ((congrArg native.map (original.natural edge)).trans (native.map_comp _ _)) }
  Nerve.transformationHomotopy change

/-- The contraction of chosen replacements is a simplicial homotopy
    valued in the genuine native marked roofs. -/
def contractNativeImage (target : Chosen attached old) :=
  contractThrough attached old base small (forget attached old) (Marked attached) (fun _ mark => mark) target

end
end NatCubical.Glue.Sections.SignatureNativeAttachmentChosenRoofs
