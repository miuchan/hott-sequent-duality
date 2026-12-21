import CubicalSignatureFullModelRowReflection
import CubicalSignatureRecoveredPrefixInitiality

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.RelativeSeedSlices

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open ProfileCompiler.Independent.RawPrefixRecovery.Models (Full)
open ProfileCompiler.Independent.PrefixLimits.CoverModels (LeftLeg)
open ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor Transformation Inverse)
open ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open RowImage (Strict Separated)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {small big : Signature J} {X Y Z : Diagram.{m,m,m} J}

/-- Restrict the actual rows of a wider signature on the same carrier,
    with strict identities, composition and separation. -/
structure Restriction (C : DiagramChain.{m,m,m,m} S J) (small big : Signature J) where
  rows : ∀ {Y : Diagram.{m,m,m} J}, RowImage.Rows (big.profile C) Y → RowImage.Rows (small.profile C) Y
  map : ∀ {Y Z : Diagram.{m,m,m} J} {first : RowImage.Rows (big.profile C) Y}
    {next : RowImage.Rows (big.profile C) Z} {carry : DiagramMap Y Z},
    DemandInterpretation.Map first next carry → DemandInterpretation.Map (rows first) (rows next) carry
  map_id : ∀ {Y : Diagram.{m,m,m} J} (records : RowImage.Rows (big.profile C) Y),
    map (Strict.id records).2 = (Strict.id (rows records)).2
  map_comp : ∀ {A B D : Diagram.{m,m,m} J}
    {first : RowImage.Rows (big.profile C) A} {middle : RowImage.Rows (big.profile C) B}
    {last : RowImage.Rows (big.profile C) D}
    {f : DiagramMap A B} {g : DiagramMap B D}
    (one : DemandInterpretation.Map first middle f) (two : DemandInterpretation.Map middle last g),
    map (composeRows one two) = composeRows (map one) (map two)
  separated : ∀ {Y : Diagram.{m,m,m} J} (records : RowImage.Rows (big.profile C) Y),
    Separated records → Separated (rows records)

namespace Restriction

variable (reduct : Restriction C small big)

def strict {first : RowImage.Rows (big.profile C) X} {next : RowImage.Rows (big.profile C) Y}
    (maps : Strict first next) : Strict (reduct.rows first) (reduct.rows next) :=
  ⟨maps.1, reduct.map maps.2⟩

theorem strict_id (records : RowImage.Rows (big.profile C) X) :
    reduct.strict (Strict.id records) = Strict.id (reduct.rows records) :=
  congrArg (Sigma.mk (RowImage.identity X)) (reduct.map_id records)

theorem strict_comp {first : RowImage.Rows (big.profile C) X} {middle : RowImage.Rows (big.profile C) Y}
    {last : RowImage.Rows (big.profile C) Z} (one : Strict first middle) (two : Strict middle last) :
    reduct.strict (one.thenMap two) = (reduct.strict one).thenMap (reduct.strict two) :=
  congrArg (Sigma.mk (composeMap one.1 two.1)) (reduct.map_comp one.2 two.2)

end Restriction

variable (reduct : Restriction C small big) (written : Presentation big)
  (seed : RowImage.Rows (small.profile C) X)

/-- A model in the comma category over the fixed original rows, with
    the chosen strict seed arrow as data. -/
structure Object where
  carrier : Diagram.{m,m,m} J
  rows : RowImage.Rows (big.profile C) carrier
  full : Full written rows
  unit : Strict seed (reduct.rows rows)

namespace Object

variable {reduct written seed}

abbrev Hom (first next : Object reduct written seed) :=
  {maps : Strict first.rows next.rows // first.unit.thenMap (reduct.strict maps) = next.unit}

def identity (model : Object reduct written seed) : Hom model model :=
  ⟨Strict.id model.rows, by rw [reduct.strict_id]; rfl⟩

def compose {source middle target : Object reduct written seed}
    (one : Hom source middle) (two : Hom middle target) : Hom source target :=
  ⟨one.val.thenMap two.val, by
    rw [reduct.strict_comp]
    exact (congrArg (fun move => Strict.thenMap move (reduct.strict two.val)) one.property).trans two.property⟩

theorem hom_ext {source target : Object reduct written seed} (separates : Separated target.rows)
    {one two : Hom source target} (same : one.val.1 = two.val.1) : one = two :=
  Subtype.ext (Strict.ext separates same)

end Object

def fullCategory : SortCategory.{m+1,m} where
  Obj := Object reduct written seed
  Hom := Object.Hom
  id := Object.identity
  thenDo := Object.compose
  id_then _ := Subtype.ext rfl
  then_id _ := Subtype.ext rfl
  assoc _ _ _ := Subtype.ext rfl

def separatedCategory : SortCategory.{m+1,m} where
  Obj := {model : Object reduct written seed // Separated model.rows}
  Hom a b := Object.Hom a.val b.val
  id model := Object.identity model.val
  thenDo := Object.compose
  id_then _ := Subtype.ext rfl
  then_id _ := Subtype.ext rfl
  assoc _ _ _ := Subtype.ext rfl

set_option hygiene false in
local notation "All" => fullCategory reduct written seed
set_option hygiene false in
local notation "Sep" => separatedCategory reduct written seed

/-- The row-image keeps the precise strict seed map by composing it
    with the projection on the same carrier. -/
noncomputable def Object.separate (model : Object reduct written seed) : (Sep).Obj :=
  ⟨⟨model.carrier, RowImage.image model.rows,
    ⟨RowImage.full model.rows model.full.1, RowImage.laws written model.full.1.functional model.full.2⟩,
    model.unit.thenMap (reduct.strict (RowImage.project model.rows model.full.1.functional))⟩,
    RowImage.image_separated model.rows⟩

noncomputable def Object.projection (model : Object reduct written seed) : Object.Hom model
    (Object.separate reduct written seed model).val :=
  ⟨RowImage.project model.rows model.full.1.functional, rfl⟩

noncomputable def Object.separateMap {source target : Object reduct written seed} (move : Object.Hom source target) :
    (Sep).Hom (Object.separate reduct written seed source) (Object.separate reduct written seed target) :=
  ⟨RowImage.descend source.rows (move.val.thenMap (RowImage.project target.rows target.full.1.functional)),
    by
      have same := congrArg Sigma.fst move.property
      exact Strict.ext (reduct.separated _ (RowImage.image_separated target.rows)) same⟩

noncomputable def reflect : Functor All Sep where
  obj := Object.separate reduct written seed
  map := Object.separateMap reduct written seed
  map_id a := Object.hom_ext (RowImage.image_separated a.rows) rfl
  map_comp {_ _ c} _ _ := Object.hom_ext (RowImage.image_separated c.rows) rfl

def inclusion : Functor Sep All where
  obj a := a.val
  map := id
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def project : Transformation (Nerve.identity All) ((reflect reduct written seed).comp (inclusion reduct written seed)) where
  component := Object.projection reduct written seed
  natural {_ b} _ := Object.hom_ext (RowImage.image_separated b.rows) rfl

def project_certified (cof : Cofibrations) (model : Object reduct written seed) :
    LeftLeg cof ((project reduct written seed).component model).val.1 :=
  ProfileCompiler.Independent.PrefixLimits.CoverModels.LeftLeg.identity model.carrier cof

theorem reflect_carrier {source target : Object reduct written seed} (move : Object.Hom source target) :
    ((reflect reduct written seed).map move).val.1 = move.val.1 :=
  rfl

def reflect_certified (cof : Cofibrations) {source target : Object reduct written seed}
    (move : Object.Hom source target) (lifts : LeftLeg cof move.val.1) :
    LeftLeg cof ((reflect reduct written seed).map move).val.1 :=
  lifts

def restriction_certified (cof : Cofibrations) {source target : Object reduct written seed}
    (move : Object.Hom source target) (lifts : LeftLeg cof move.val.1) :
    LeftLeg cof (reduct.strict move.val).1 :=
  lifts

noncomputable def projectSeparated :
    Transformation (Nerve.identity Sep) ((inclusion reduct written seed).comp (reflect reduct written seed)) where
  component model := Object.projection reduct written seed model.val
  natural {_ b} _ := Object.hom_ext (RowImage.image_separated b.val.rows) rfl

noncomputable def separatedInverse (model : (Sep).Obj) :
    Inverse ((projectSeparated reduct written seed).component model) :=
  ⟨⟨RowImage.rep model.val.rows, Strict.ext (reduct.separated _ model.property) rfl⟩,
    Object.hom_ext model.property rfl, Object.hom_ext (RowImage.image_separated model.val.rows) rfl⟩

/-- Existing relative saturation supplies the full model, the exact
    strict seed map, and carrier uniqueness against strict target maps. -/
structure FreeData where
  model : Object reduct written seed
  initial : ∀ target : Object reduct written seed,
    ∃ maps : DiagramMap model.carrier target.carrier,
      Nonempty (DemandInterpretation.Map model.rows target.rows maps) ∧
      composeMap model.unit.1 maps = target.unit.1 ∧
      ∀ other, DemandInterpretation.Map model.rows target.rows other →
        composeMap model.unit.1 other = target.unit.1 → other = maps

variable (free : FreeData reduct written seed)

noncomputable def center : (Sep).Obj := Object.separate reduct written seed free.model

/-- The separated slice has genuine initiality on complete strict
    maps, including equality on the literal chosen seed rows. -/
theorem initial (target : (Sep).Obj) :
    ∃ unique : (Sep).Hom (center reduct written seed free) target,
      ∀ arrow : (Sep).Hom (center reduct written seed free) target, arrow = unique := by
  obtain ⟨map, ⟨witness⟩, agrees, unique⟩ := free.initial target.val
  let descended := RowImage.descend free.model.rows (⟨map,witness⟩ : Strict free.model.rows target.val.rows)
  have seedEquality :
      (center reduct written seed free).val.unit.thenMap (reduct.strict descended) = target.val.unit :=
    Strict.ext (reduct.separated _ target.property) agrees
  refine ⟨⟨descended,seedEquality⟩, ?_⟩
  intro arrow
  apply Object.hom_ext target.property
  have seedMap := congrArg Sigma.fst arrow.property
  exact unique arrow.val.1 (Strict.thenMap (RowImage.project free.model.rows free.model.full.1.functional) arrow.val).2 seedMap

noncomputable def initialArrow (target : (Sep).Obj) : (Sep).Hom (center reduct written seed free) target :=
  Classical.choose (initial reduct written seed free target)

theorem initialArrow_eq (target : (Sep).Obj) (arrow : (Sep).Hom (center reduct written seed free) target) :
    arrow = initialArrow reduct written seed free target :=
  Classical.choose_spec (initial reduct written seed free target) arrow

universe u v w x

def constant {D : SortCategory.{u,v}} {E : SortCategory.{w,x}} (object : E.Obj) : Functor D E where
  obj _ := object
  map _ := E.id object
  map_id _ := rfl
  map_comp _ _ := (E.id_then (E.id object)).symm

noncomputable def separatedContraction :
    Transformation (constant (D := Sep) (center reduct written seed free)) (Nerve.identity Sep) where
  component := initialArrow reduct written seed free
  natural {_ b} _ :=
    (initialArrow_eq reduct written seed free b _).trans (initialArrow_eq reduct written seed free b _).symm

noncomputable def constantToImage :
    Transformation (constant (D := All) (center reduct written seed free).val)
      ((reflect reduct written seed).comp (inclusion reduct written seed)) where
  component model := initialArrow reduct written seed free (Object.separate reduct written seed model)
  natural {_ b} _ :=
    (initialArrow_eq reduct written seed free (Object.separate reduct written seed b) _).trans
      (initialArrow_eq reduct written seed free (Object.separate reduct written seed b) _).symm

/-- The two homotopies contract the ordinary full comma nerve by way
    of the row-image functor. Both use all simplex dimensions and every
    simplicial restriction. The projection leg is certified. -/
structure Contraction where
  point : (All).Obj
  throughImage : Nerve.SimplicialHomotopy (Nerve.identity All)
    ((reflect reduct written seed).comp (inclusion reduct written seed))
  fromPoint : Nerve.SimplicialHomotopy (constant (D := All) point)
    ((reflect reduct written seed).comp (inclusion reduct written seed))

noncomputable def nerveContraction : Contraction reduct written seed where
  point := (center reduct written seed free).val
  throughImage := Nerve.transformationHomotopy (project reduct written seed)
  fromPoint := Nerve.transformationHomotopy (constantToImage reduct written seed free)

noncomputable def separatedNerveContraction :
    Nerve.SimplicialHomotopy (constant (D := Sep) (center reduct written seed free)) (Nerve.identity Sep) :=
  Nerve.transformationHomotopy (separatedContraction reduct written seed free)

section ProjectionLocalization

private theorem transform_ext {D : SortCategory.{u,v}} {E : SortCategory.{w,x}}
    {F G : Functor D E} {first next : Transformation F G}
    (same : first.component = next.component) : first = next := by
  cases first
  cases next
  cases same
  rfl

universe y z

private def postcompose {D : SortCategory.{u,v}} {E : SortCategory.{w,x}} {B : SortCategory.{y,z}}
    {F G : Functor D E} (forward : Functor E B) (eta : Transformation F G) :
    Transformation (F.comp forward) (G.comp forward) where
  component model := forward.map (eta.component model)
  natural {_ _} arrow :=
    (forward.map_comp (F.map arrow) _).symm.trans
      ((congrArg forward.map (eta.natural arrow)).trans (forward.map_comp _ (G.map arrow)))

private def precompose {D : SortCategory.{u,v}} {E : SortCategory.{w,x}} {B : SortCategory.{y,z}}
    {F G : Functor E B} (start : Functor D E) (eta : Transformation F G) :
    Transformation (start.comp F) (start.comp G) :=
  ⟨fun model => eta.component (start.obj model), fun arrow => eta.natural (start.map arrow)⟩

private def twoChanges {D : SortCategory.{u,v}} {E : SortCategory.{w,x}}
    {F G H : Functor D E} (first : Transformation F G) (next : Transformation G H) : Transformation F H where
  component model := E.thenDo (first.component model) (next.component model)
  natural {a b} arrow := by
    calc
      E.thenDo (F.map arrow) (E.thenDo (first.component b) (next.component b)) =
          E.thenDo (E.thenDo (F.map arrow) (first.component b)) (next.component b) := (E.assoc _ _ _).symm
      _ = E.thenDo (E.thenDo (first.component a) (G.map arrow)) (next.component b) :=
        congrArg (fun edge => E.thenDo edge (next.component b)) (first.natural arrow)
      _ = E.thenDo (first.component a) (E.thenDo (G.map arrow) (next.component b)) := E.assoc _ _ _
      _ = E.thenDo (first.component a) (E.thenDo (next.component a) (H.map arrow)) :=
        congrArg (E.thenDo (first.component a)) (next.natural arrow)
      _ = E.thenDo (E.thenDo (first.component a) (next.component a)) (H.map arrow) := (E.assoc _ _ _).symm

private def reverseChanges {D : SortCategory.{u,v}} {E : SortCategory.{w,x}} {F G : Functor D E}
    (eta : Transformation F G) (inverses : ∀ model, Inverse (eta.component model)) : Transformation G F where
  component model := (inverses model).inv
  natural {a b} arrow := by
    apply Inverse.cancel_left (inverses a)
    calc
      E.thenDo (eta.component a) (E.thenDo (G.map arrow) (inverses b).inv) =
          E.thenDo (E.thenDo (eta.component a) (G.map arrow)) (inverses b).inv := (E.assoc _ _ _).symm
      _ = E.thenDo (E.thenDo (F.map arrow) (eta.component b)) (inverses b).inv :=
        congrArg (fun edge => E.thenDo edge (inverses b).inv) (eta.natural arrow).symm
      _ = E.thenDo (F.map arrow) (E.thenDo (eta.component b) (inverses b).inv) := E.assoc _ _ _
      _ = F.map arrow :=
        (congrArg (E.thenDo (F.map arrow)) (inverses b).forward_inv).trans (E.then_id _)
      _ = E.thenDo (E.thenDo (eta.component a) (inverses a).inv) (F.map arrow) :=
        (E.id_then _).symm.trans (congrArg (fun edge => E.thenDo edge (F.map arrow)) (inverses a).forward_inv.symm)
      _ = E.thenDo (eta.component a) (E.thenDo (inverses a).inv (F.map arrow)) := E.assoc _ _ _

private def mappedInverse {D : SortCategory.{u,v}} {E : SortCategory.{w,x}} (F : Functor D E)
    {a b : D.Obj} {arrow : D.Hom a b} (inv : Inverse arrow) : Inverse (F.map arrow) :=
  ⟨F.map inv.inv,
    (F.map_comp arrow inv.inv).symm.trans ((congrArg F.map inv.forward_inv).trans (F.map_id a)),
    (F.map_comp inv.inv arrow).symm.trans ((congrArg F.map inv.inv_forward).trans (F.map_id b))⟩

variable (E : SortCategory.{w,x})

/-- Localization at exactly the row projections. The factorization is
    equipped with a natural isomorphism. -/
structure ProjectionFactor (original : Functor All E) where
  lifted : Functor Sep E
  comparison : Transformation original ((reflect reduct written seed).comp lifted)
  isIso : ∀ target, Inverse (comparison.component target)

noncomputable def factorProjections (original : Functor All E)
    (inverts : ∀ target, Inverse (original.map ((project reduct written seed).component target))) :
    ProjectionFactor reduct written seed E original where
  lifted := (inclusion reduct written seed).comp original
  comparison := postcompose original (project reduct written seed)
  isIso := inverts

noncomputable def ProjectionFactor.inverse {original : Functor All E} (factor : ProjectionFactor reduct written seed E original) :
    Transformation ((reflect reduct written seed).comp factor.lifted) original :=
  reverseChanges factor.comparison factor.isIso

/-- Any functor on the separated slice inverts the actual projections
    after precomposition with the row-image reflector. -/
noncomputable def reflectedProjectionInverse (lifted : Functor Sep E) (model : (All).Obj) :
    Inverse (((reflect reduct written seed).comp lifted).map ((project reduct written seed).component model)) := by
  have compare : (reflect reduct written seed).map ((project reduct written seed).component model) =
      (projectSeparated reduct written seed).component ((reflect reduct written seed).obj model) :=
    Object.hom_ext (RowImage.image_separated ((reflect reduct written seed).obj model).val.rows) rfl
  exact (congrArg lifted.map compare).symm ▸
    mappedInverse lifted (separatedInverse reduct written seed ((reflect reduct written seed).obj model))

variable {E} {F G : Functor Sep E}

noncomputable def restrictChange (change : Transformation F G) :
    Transformation ((reflect reduct written seed).comp F) ((reflect reduct written seed).comp G) :=
  precompose (reflect reduct written seed) change

noncomputable def liftChange
    (change : Transformation ((reflect reduct written seed).comp F) ((reflect reduct written seed).comp G)) :
    Transformation F G :=
  let projectOnSep := projectSeparated reduct written seed
  let undo := reverseChanges projectOnSep (separatedInverse reduct written seed)
  twoChanges (postcompose F projectOnSep)
    (twoChanges (precompose (inclusion reduct written seed) change) (postcompose G undo))

/-- Precomposition with the reflector is full on natural
    transformations, with equality on all actual components. -/
theorem restrict_liftChange
    (change : Transformation ((reflect reduct written seed).comp F) ((reflect reduct written seed).comp G)) :
    restrictChange reduct written seed (liftChange reduct written seed change) = change := by
  apply transform_ext
  funext model
  let sep := (reflect reduct written seed).obj model
  let intoImage := (projectSeparated reduct written seed).component sep
  let inverse := (separatedInverse reduct written seed sep).inv
  have same : (reflect reduct written seed).map ((project reduct written seed).component model) = intoImage :=
    Object.hom_ext (RowImage.image_separated sep.val.rows) rfl
  have nat : E.thenDo (F.map intoImage) (change.component sep.val) =
      E.thenDo (change.component model) (G.map intoImage) := by
    rw [← same]
    exact change.natural ((project reduct written seed).component model)
  change E.thenDo (F.map intoImage) (E.thenDo (change.component sep.val) (G.map inverse)) = change.component model
  have middle := congrArg (fun edge : E.Hom (F.obj sep) (G.obj ((reflect reduct written seed).obj sep.val)) =>
    E.thenDo edge (G.map inverse)) nat
  have cancel :=
    (congrArg (E.thenDo (change.component model))
      (mappedInverse G (separatedInverse reduct written seed sep)).forward_inv).trans (E.then_id _)
  exact (E.assoc (F.map intoImage) (change.component sep.val) (G.map inverse)).symm.trans
    (middle.trans ((E.assoc (change.component model) (G.map intoImage) (G.map inverse)).trans cancel))

/-- Precomposition is also faithful, so localization at the
    projections has the full functor and transformation property. -/
theorem lift_restrictChange (change : Transformation F G) :
    liftChange reduct written seed (restrictChange reduct written seed change) = change := by
  apply transform_ext
  funext model
  let intoImage := (projectSeparated reduct written seed).component model
  let inverse := (separatedInverse reduct written seed model).inv
  change E.thenDo (F.map intoImage)
      (E.thenDo (change.component ((reflect reduct written seed).obj model.val)) (G.map inverse)) = change.component model
  let induced := (reflect reduct written seed).obj model.val
  have middle := congrArg (fun edge : E.Hom (F.obj model) (G.obj induced) =>
    E.thenDo edge (G.map inverse)) (change.natural intoImage)
  have cancel :=
    (congrArg (E.thenDo (change.component model))
      (mappedInverse G (separatedInverse reduct written seed model)).forward_inv).trans (E.then_id _)
  exact (E.assoc (F.map intoImage) (change.component induced) (G.map inverse)).symm.trans
    (middle.trans ((E.assoc (change.component model) (G.map intoImage) (G.map inverse)).trans cancel))

end ProjectionLocalization

namespace Restriction

/-- The native operation reindexing supplies a restriction with
    literal composition and keeps separation at each retained op. -/
def indexed {L : Type m} (lookup : L → big.Constructor) :
    Restriction C (OperationReindex.indexed big lookup) big where
  rows := OperationReindex.records big lookup
  map := OperationReindex.rowMap big lookup _
  map_id _ := rfl
  map_comp _ _ := rfl
  separated := by
    intro Y records separates op one next same
    exact separates one next same

end Restriction

namespace AcceptedChains

open ProfileCompiler.Independent.AppendConstruction
open DeclarativeRaw.Named (Names)

variable {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "StageType" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

variable {earlier terminal : StageType}

private theorem chainMapId (chain : AdaptiveSequential.Chain earlier terminal) (records : terminal.Rows Y) :
    chain.restrictMap (Strict.id records).2 = (Strict.id (chain.reduct records)).2 := by
  induction chain with
  | nil => rfl
  | snoc _ step ih => exact ih (step.reduct records)

private theorem chainMapComp (chain : AdaptiveSequential.Chain earlier terminal)
    {V W : Diagram.{m,m,m} J} {first : terminal.Rows X} {middle : terminal.Rows V} {last : terminal.Rows W}
    {f : DiagramMap X V} {g : DiagramMap V W}
    (one : DemandInterpretation.Map first middle f) (two : DemandInterpretation.Map middle last g) :
    chain.restrictMap (composeRows one two) = composeRows (chain.restrictMap one) (chain.restrictMap two) := by
  induction chain with
  | nil => rfl
  | snoc _ step ih => exact ih (step.restrictMap one) (step.restrictMap two)

private theorem chainSeparated (chain : AdaptiveSequential.Chain earlier terminal) (records : terminal.Rows Y)
    (separates : Separated records) : Separated (chain.reduct records) := by
  induction chain with
  | nil => exact separates
  | snoc _ step ih =>
    apply ih (step.reduct records)
    exact fun _ _ agrees => separates _ _ agrees

noncomputable def routeRestriction (chain : AdaptiveSequential.Chain earlier terminal) :
    Restriction C earlier.signature terminal.signature where
  rows := chain.reduct
  map := chain.restrictMap
  map_id := chainMapId chain
  map_comp := chainMapComp chain
  separated := chainSeparated chain

/-- The result applies to the actual semantic chain, with no
    finite-layout hypothesis on the constituent declarations. -/
noncomputable def certificate (chain : AdaptiveSequential.Chain earlier terminal) (seed : earlier.Rows X) :
    FreeData (routeRestriction chain) terminal.written seed where
  model := ⟨(chain.oneShot seed).carrier, (chain.oneShot seed).rows, chain.oneShot_full seed,
    ⟨chain.oneShotUnit seed, chain.oneShotUnitRows seed⟩⟩
  initial target := chain.oneShot_initial seed target.rows target.full target.unit.1 target.unit.2

noncomputable def contract (chain : AdaptiveSequential.Chain earlier terminal) (seed : earlier.Rows X) :
    Contraction (routeRestriction chain) terminal.written seed :=
  nerveContraction (routeRestriction chain) terminal.written seed (certificate chain seed)

end AcceptedChains

namespace RecoveredPrefixes

open ProfileCompiler (Table)
open ProfileCompiler.Independent (Body Compiled)
open ProfileCompiler.Independent.RawPrefixRecovery.Models (Family)
open ProfileCompiler.Independent.RawPrefixRecovery.Models.Family (freeWhole seedRows seedRowsMap)
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open OrderedUnion (StageOrder)

variable {SortLabel VarLabel Token Root Label Index : Type m} [StageOrder Index]
  {whole : Table SortLabel VarLabel Token Root Label} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {body : Body (J := J) whole}
  {policy : ∀ header : Table.Checked sorts whole, DeclarativeRaw.Named.Source.GuardPolicy (sig := header.signature) C}
  {compiler : Compiled body sortEq Assembly.classical policy}
  (family : Family (Index := Index) whole body compiler) (origin : Index)
  (seed : RowImage.Rows ((family.signatureAt origin).profile C) X)

def prefixRestriction : Restriction C (family.signatureAt origin) compiler.headers.signature :=
  Restriction.indexed (C := C) (big := compiler.headers.signature) (family.into origin)

/-- The whole compiler is fixed, and the original seed may come from
    any actually recovered prefix. No finite signature layout is used. -/
noncomputable def certificate :
    FreeData (prefixRestriction family origin) compiler.result.certificate.lower seed where
  model :=
    let wholeFree := freeWhole family seed
    ⟨wholeFree.carrier, wholeFree.rows, wholeFree.full, ⟨wholeFree.unit, wholeFree.assigned⟩⟩
  initial target :=
    PresentationEquivalence.RelativeModel.initial compiler.result.certificate.lower
      (seedRows family seed) compiler.result.certificate.typed
      target.rows target.full.1 target.full.2 target.unit.1 (seedRowsMap family seed target.unit.2)

noncomputable def contract :
    Contraction (prefixRestriction family origin) compiler.result.certificate.lower seed :=
  nerveContraction (prefixRestriction family origin) compiler.result.certificate.lower seed (certificate family origin seed)

end RecoveredPrefixes

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.RelativeSeedSlices
