import CubicalSignatureAdaptiveRoofUnitHomotopy

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

open Signature LedgerIteration ConstructorCharts
open RoofLocalization (Functor Inverse)
open DeclarativeRaw.Named (Names)
open RawPrefixRecovery.Models (Rows)

universe m u v w x y z

namespace Nerve

namespace EdgePath

variable {D : SortCategory.{u,v}} {E : SortCategory.{w,x}} {K : SortCategory.{y,z}}

def map (F : Functor D E) : ∀ {a b}, EdgePath D a b → EdgePath E (F.obj a) (F.obj b)
  | _, _, .constant a => .constant (F.obj a)
  | _, _, .edge arrow => .edge (F.map arrow)
  | _, _, .backward arrow => .backward (F.map arrow)
  | _, _, .thenPath first next => .thenPath (map F first) (map F next)

def reverse : ∀ {a b}, EdgePath D a b → EdgePath D b a
  | _, _, .constant a => .constant a
  | _, _, .edge arrow => .backward arrow
  | _, _, .backward arrow => .edge arrow
  | _, _, .thenPath first next => .thenPath (reverse next) (reverse first)

def retag {a b a' b' : D.Obj} (sameA : a = a') (sameB : b = b') (path : EdgePath D a b) :
    EdgePath D a' b' :=
  sameA ▸ sameB ▸ path

theorem map_identity {a b : D.Obj} (path : EdgePath D a b) :
    path.map (Nerve.identity D) = path := by
  induction path with
  | constant | edge | backward => rfl
  | thenPath _ _ first next => exact congr (congrArg EdgePath.thenPath first) next

theorem map_comp (F : Functor D E) (G : Functor E K) {a b : D.Obj} (path : EdgePath D a b) :
    (path.map F).map G = path.map (F.comp G) := by
  induction path with
  | constant | edge | backward => rfl
  | thenPath _ _ first next => exact congr (congrArg EdgePath.thenPath first) next

theorem map_congr {F G : Functor D E} (same : F = G) {a b : D.Obj} (path : EdgePath D a b) :
    retag (congrArg (fun f => f.obj a) same) (congrArg (fun f => f.obj b) same) (path.map F) = path.map G := by
  cases same
  rfl

theorem map_retag {a b a' b' : D.Obj} (F : Functor D E) (sameA : a = a') (sameB : b = b')
    (path : EdgePath D a b) :
      (retag sameA sameB path).map F = retag (congrArg F.obj sameA) (congrArg F.obj sameB) (path.map F) := by
  cases sameA
  cases sameB
  rfl

theorem map_inverse (F : Functor D E) (G : Functor E D) (inverse : F.comp G = Nerve.identity D)
    {a b : D.Obj} (path : EdgePath D a b) :
    retag (congrArg (fun f => f.obj a) inverse) (congrArg (fun f => f.obj b) inverse) ((path.map F).map G) = path :=
  (congrArg (retag _ _) (map_comp F G path)).trans ((map_congr inverse path).trans (map_identity path))

theorem reverse_twice {a b : D.Obj} (path : EdgePath D a b) : path.reverse.reverse = path := by
  induction path with
  | constant | edge | backward => rfl
  | thenPath _ _ first next => exact congr (congrArg EdgePath.thenPath first) next

end EdgePath

namespace EdgeHomotopy

variable {D : SortCategory.{u,v}} {E : SortCategory.{w,x}}

theorem map (F : Functor D E) {a b : D.Obj} {p q : EdgePath D a b} (same : EdgeHomotopy p q) :
    EdgeHomotopy (p.map F) (q.map F) := by
  induction same with
  | identity a =>
    change EdgeHomotopy (.edge (F.map (D.id a))) (.constant (F.obj a))
    rw [F.map_id]
    exact .identity _
  | triangle first next =>
    change EdgeHomotopy (.thenPath (.edge (F.map first)) (.edge (F.map next))) (.edge (F.map (D.thenDo first next)))
    rw [F.map_comp]
    exact .triangle _ _
  | cancel arrow => exact .cancel (F.map arrow)
  | cancelBackward arrow => exact .cancelBackward (F.map arrow)
  | refl path => exact .refl (path.map F)
  | before first _ same => exact .before (first.map F) same
  | after next _ same => exact .after (next.map F) same
  | leftUnit path => exact .leftUnit (path.map F)
  | rightUnit path => exact .rightUnit (path.map F)
  | assoc p q r => exact .assoc (p.map F) (q.map F) (r.map F)
  | symm _ same => exact .symm same
  | trans _ _ first next => exact .trans first next

theorem retag {a b a' b' : D.Obj} (sameA : a = a') (sameB : b = b') {p q : EdgePath D a b}
    (same : EdgeHomotopy p q) : EdgeHomotopy (p.retag sameA sameB) (q.retag sameA sameB) := by
  cases sameA
  cases sameB
  exact same

theorem cancel_path {a b : D.Obj} (path : EdgePath D a b) :
    EdgeHomotopy (path.thenPath path.reverse) (.constant a) := by
  induction path with
  | constant a => exact .rightUnit (.constant a)
  | edge arrow => exact .cancel arrow
  | backward arrow => exact .cancelBackward arrow
  | thenPath first next cancelFirst cancelNext =>
    exact (EdgeHomotopy.assoc first next (next.reverse.thenPath first.reverse)).symm.trans
      ((EdgeHomotopy.before first (EdgeHomotopy.assoc next next.reverse first.reverse)).trans
        ((EdgeHomotopy.before first (EdgeHomotopy.after first.reverse cancelNext)).trans
          ((EdgeHomotopy.before first (EdgeHomotopy.leftUnit first.reverse)).trans cancelFirst)))

theorem cancel_reverse_path {a b : D.Obj} (path : EdgePath D a b) :
    EdgeHomotopy (path.reverse.thenPath path) (.constant b) := by
  have inverse := cancel_path path.reverse
  simpa only [EdgePath.reverse_twice] using inverse

end EdgeHomotopy

abbrev PathClass (D : SortCategory.{u,v}) (a b : D.Obj) :=
  Quot (fun p q : EdgePath D a b => EdgeHomotopy p q)

namespace PathClass

variable {D : SortCategory.{u,v}} {E : SortCategory.{w,x}} {a b c d : D.Obj}

def map (F : Functor D E) : PathClass D a b → PathClass E (F.obj a) (F.obj b) :=
  Quot.lift (fun p => Quot.mk _ (p.map F)) (fun _ _ same => Quot.sound (same.map F))

def retag {a' b' : D.Obj} (sameA : a = a') (sameB : b = b') : PathClass D a b → PathClass D a' b' :=
  Quot.lift (fun p => Quot.mk _ (p.retag sameA sameB)) (fun _ _ same => Quot.sound (same.retag sameA sameB))

def constant (a : D.Obj) : PathClass D a a :=
  Quot.mk _ (EdgePath.constant a)

def comp (first : PathClass D a b) (next : PathClass D b c) : PathClass D a c :=
  Quot.lift (fun p => Quot.lift (fun q => Quot.mk _ (EdgePath.thenPath p q))
    (fun _ _ same => Quot.sound (.before p same)) next)
    (fun _ _ same => by
      induction next using Quot.ind with
      | mk q => exact Quot.sound (.after q same)) first

theorem map_comp (F : Functor D E) (first : PathClass D a b) (next : PathClass D b c) :
    map F (comp first next) = comp (map F first) (map F next) := by
  induction first using Quot.ind
  induction next using Quot.ind
  rfl

theorem retag_comp {a' b' c' : D.Obj} (sameA : a = a') (sameB : b = b') (sameC : c = c')
    (first : PathClass D a b) (next : PathClass D b c) :
    retag sameA sameC (comp first next) = comp (retag sameA sameB first) (retag sameB sameC next) := by
  cases sameA
  cases sameB
  cases sameC
  induction first using Quot.ind
  induction next using Quot.ind
  rfl

/-- Path classes retain composition and identities before passing
    to connected components of the nerve. -/
def category (D : SortCategory.{u,v}) : SortCategory.{u,max u v} where
  Obj := D.Obj
  Hom := PathClass D
  id := constant
  thenDo := comp
  id_then arrow := by
    induction arrow using Quot.ind with
    | mk p => exact Quot.sound (.leftUnit p)
  then_id arrow := by
    induction arrow using Quot.ind with
    | mk p => exact Quot.sound (.rightUnit p)
  assoc first next last := by
    induction first using Quot.ind with
    | mk p =>
      induction next using Quot.ind with
      | mk q =>
        induction last using Quot.ind with
        | mk r => exact (Quot.sound (.assoc p q r)).symm

theorem map_inverse {D : SortCategory.{u,v}} {E : SortCategory.{w,x}}
    (F : Functor D E) (G : Functor E D) (inverse : F.comp G = Nerve.identity D)
    {a b : D.Obj} (path : PathClass D a b) :
    retag (congrArg (fun f => f.obj a) inverse) (congrArg (fun f => f.obj b) inverse) (map G (map F path)) = path := by
  induction path using Quot.ind with
  | mk path => exact congrArg (Quot.mk _) (EdgePath.map_inverse F G inverse path)

/-- Every relative path class is invertible, so the literal path
    category above is a groupoid. -/
theorem every_invertible (arrow : (category D).Hom a b) : Nonempty (Inverse arrow) := by
  induction arrow using Quot.ind with
  | mk path =>
    exact ⟨⟨Quot.mk _ path.reverse,
      Quot.sound (EdgeHomotopy.cancel_path path), Quot.sound (EdgeHomotopy.cancel_reverse_path path)⟩⟩

end PathClass

abbrev Connected (D : SortCategory.{u,v}) (a b : D.Obj) := Nonempty (EdgePath D a b)

abbrev Components (D : SortCategory.{u,v}) := Quot (Connected D)

namespace Components

variable {D : SortCategory.{u,v}} {E : SortCategory.{w,x}}

def map (F : Functor D E) : Components D → Components E :=
  Quot.lift (fun vertex => Quot.mk _ (F.obj vertex))
    (fun _ _ connection => connection.elim (fun path => Quot.sound ⟨path.map F⟩))

theorem map_inverse (F : Functor D E) (G : Functor E D) (inverse : F.comp G = Nerve.identity D)
    (component : Components D) : map G (map F component) = component := by
  induction component using Quot.ind with
  | mk vertex => exact congrArg (Quot.mk _) (congrArg (fun functor => functor.obj vertex) inverse)

end Components

theorem connected_iff_zigzag {D : SortCategory.{m+1,v}} {a b : D.Obj} :
    Connected D a b ↔ Zigzag (fun x y => Nonempty (D.Hom x y)) a b := by
  constructor
  · rintro ⟨path⟩
    induction path with
    | constant a => exact .refl a
    | edge arrow => exact .step ⟨arrow⟩
    | backward arrow => exact .reverse (.step ⟨arrow⟩)
    | thenPath _ _ first next => exact .trans first next
  · intro zigzag
    induction zigzag with
    | refl a => exact ⟨.constant a⟩
    | step edge => exact edge.elim (fun arrow => ⟨.edge arrow⟩)
    | reverse _ prior => exact prior.elim (fun path => ⟨path.reverse⟩)
    | trans _ _ first next => exact first.elim (fun p => next.elim (fun q => ⟨p.thenPath q⟩))

def compareComponents (D : SortCategory.{m+1,v}) :
    Components D → Quot (Zigzag (fun x y => Nonempty (D.Hom x y))) :=
  Quot.lift (fun vertex => Quot.mk _ vertex)
    (fun _ _ related => Quot.sound (connected_iff_zigzag.mp related))

def recoverComponents (D : SortCategory.{m+1,v}) :
    Quot (Zigzag (fun x y => Nonempty (D.Hom x y))) → Components D :=
  Quot.lift (fun vertex => Quot.mk _ vertex)
    (fun _ _ related => Quot.sound (connected_iff_zigzag.mpr related))

theorem recover_compare_components (D : SortCategory.{m+1,v}) (component : Components D) :
    recoverComponents D (compareComponents D component) = component := by
  induction component using Quot.ind
  rfl

theorem compare_recover_components (D : SortCategory.{m+1,v})
    (representative : Quot (Zigzag (fun x y => Nonempty (D.Hom x y)))) :
    compareComponents D (recoverComponents D representative) = representative := by
  induction representative using Quot.ind
  rfl

end Nerve

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts) (cof : Cofibrations) {X Y : Diagram.{m,m,m} J}
  (source : Rows (C := C) header.signature X) (target : Rows (C := C) header.signature Y)

set_option hygiene false in
local notation "Whole" => wholeCategory covers cof source target sortEq
set_option hygiene false in
local notation "Pieces" => overlapCategory covers cof source target sortEq
set_option hygiene false in
local notation "View" => restrict (sortEq := sortEq) covers cof source target
set_option hygiene false in
local notation "Realize" => reassemble (sortEq := sortEq) covers cof source target

section RelativePaths

variable {a b c : (Whole).Obj}

private theorem whole_obj_return (object : (Whole).Obj) : (Realize).obj ((View).obj object) = object :=
  congrArg (fun F => F.obj object) (reassemble_restrict covers cof source target)

noncomputable def restrictPath (path : Nerve.EdgePath Whole a b) :
    Nerve.EdgePath Pieces ((View).obj a) ((View).obj b) :=
  path.map (View)

noncomputable def assemblePath (path : Nerve.EdgePath Pieces ((View).obj a) ((View).obj b)) :
    Nerve.EdgePath Whole a b :=
  (path.map (Realize)).retag (whole_obj_return covers cof source target a) (whole_obj_return covers cof source target b)

theorem assemble_restrict_path (path : Nerve.EdgePath Whole a b) :
    assemblePath covers cof source target (restrictPath covers cof source target path) = path :=
  Nerve.EdgePath.map_inverse (View) (Realize) (reassemble_restrict covers cof source target) path

theorem restrict_assemble_path (path : Nerve.EdgePath Pieces ((View).obj a) ((View).obj b)) :
    restrictPath covers cof source target (assemblePath covers cof source target path) = path := by
  refine (Nerve.EdgePath.map_retag (View) (whole_obj_return covers cof source target a)
    (whole_obj_return covers cof source target b) (path.map (Realize))).trans ?_
  exact Nerve.EdgePath.map_inverse (Realize) (View) (restrict_reassemble covers cof source target) path

/-- Any two actual paths with specified endpoints are homotopic
    exactly when their restrictions are relatively homotopic. -/
theorem relative_paths_iff (first next : Nerve.EdgePath Whole a b) :
    Nerve.EdgeHomotopy (restrictPath covers cof source target first) (restrictPath covers cof source target next) ↔
      Nerve.EdgeHomotopy first next := by
  constructor
  · intro same
    have lifted := (same.map (Realize)).retag
      (whole_obj_return covers cof source target a) (whole_obj_return covers cof source target b)
    exact (assemble_restrict_path covers cof source target first) ▸
      ((assemble_restrict_path covers cof source target next) ▸ lifted)
  · exact fun same => same.map (View)

noncomputable def restrictPathClass (path : Nerve.PathClass Whole a b) :
    Nerve.PathClass Pieces ((View).obj a) ((View).obj b) :=
  Nerve.PathClass.map (View) path

noncomputable def assemblePathClass (path : Nerve.PathClass Pieces ((View).obj a) ((View).obj b)) :
    Nerve.PathClass Whole a b :=
  Nerve.PathClass.retag (whole_obj_return covers cof source target a) (whole_obj_return covers cof source target b)
    (Nerve.PathClass.map (Realize) path)

theorem assemble_restrict_pathClass (path : Nerve.PathClass Whole a b) :
    assemblePathClass covers cof source target (restrictPathClass covers cof source target path) = path :=
  Nerve.PathClass.map_inverse (View) (Realize) (reassemble_restrict covers cof source target) path

theorem restrict_assemble_pathClass (path : Nerve.PathClass Pieces ((View).obj a) ((View).obj b)) :
    restrictPathClass covers cof source target (assemblePathClass covers cof source target path) = path := by
  induction path using Quot.ind with
  | mk path => exact congrArg (Quot.mk _) (restrict_assemble_path covers cof source target path)

theorem restrictPathClass_comp (first : Nerve.PathClass Whole a b) (next : Nerve.PathClass Whole b c) :
    restrictPathClass covers cof source target (Nerve.PathClass.comp first next) =
      Nerve.PathClass.comp (restrictPathClass covers cof source target first) (restrictPathClass covers cof source target next) :=
  Nerve.PathClass.map_comp (View) first next

end RelativePaths

section Components

set_option hygiene false in
local notation "WholeQuotient" => WholeClasses (sortEq := sortEq) covers cof source target
set_option hygiene false in
local notation "OverlapQuotient" => OverlapClasses (sortEq := sortEq) covers cof source target

/-- Connected components of the actual global strict roof nerve are
    exactly the ordinary localization's roof classes. -/
noncomputable def wholeClassOf : Nerve.Components Whole → WholeQuotient :=
  Nerve.compareComponents Whole

noncomputable def componentOfWholeClass : WholeQuotient → Nerve.Components Whole :=
  Nerve.recoverComponents Whole

noncomputable def overlapClassOf : Nerve.Components Pieces → OverlapQuotient :=
  Nerve.compareComponents Pieces

noncomputable def componentOfOverlapClass : OverlapQuotient → Nerve.Components Pieces :=
  Nerve.recoverComponents Pieces

theorem component_whole_inverse (component : Nerve.Components Whole) :
    componentOfWholeClass covers cof source target (wholeClassOf covers cof source target component) = component :=
  Nerve.recover_compare_components Whole component

theorem whole_component_inverse (roof : WholeQuotient) :
    wholeClassOf covers cof source target (componentOfWholeClass covers cof source target roof) = roof :=
  Nerve.compare_recover_components Whole roof

theorem component_overlap_inverse (component : Nerve.Components Pieces) :
    componentOfOverlapClass covers cof source target (overlapClassOf covers cof source target component) = component :=
  Nerve.recover_compare_components Pieces component

theorem overlap_component_inverse (roof : OverlapQuotient) :
    overlapClassOf covers cof source target (componentOfOverlapClass covers cof source target roof) = roof :=
  Nerve.compare_recover_components Pieces roof

theorem component_restrict (component : Nerve.Components Whole) :
    overlapClassOf covers cof source target (Nerve.Components.map (View) component) =
      restrictClass (sortEq := sortEq) covers cof source target (wholeClassOf covers cof source target component) := by
  induction component using Quot.ind
  rfl

theorem component_assemble (component : Nerve.Components Pieces) :
    wholeClassOf covers cof source target (Nerve.Components.map (Realize) component) =
      assembleClass (sortEq := sortEq) covers cof source target (overlapClassOf covers cof source target component) := by
  induction component using Quot.ind
  rfl

end Components

section Composition

variable {Z : Diagram.{m,m,m} J} (finish : Rows (C := C) header.signature Z)
  (functional : TargetEvaluation.Functional target)

set_option hygiene false in
local notation "Category(" first "," last ")" => wholeCategory covers cof first last sortEq
set_option hygiene false in
local notation "RoofOf(" first "," last ")" => WholeRoof (sortEq := sortEq) covers cof first last
set_option hygiene false in
local notation "ClassOf(" first "," last ")" => WholeClasses (sortEq := sortEq) covers cof first last

noncomputable def composeFixedRight (right : RoofOf(target,finish)) :
    Functor (Category(source,target)) (Category(source,finish)) where
  obj first := composeRoofs covers functional first right
  map {first later} refine' := composeMoves covers cof source target finish functional
    (a := first) (a' := later) (b := right) (b' := right) refine' (Refinement.identity covers right.2)
  map_id first := composeMoves_id covers cof source target finish functional first right
  map_comp first next := composeMoves_comp covers cof source target finish functional first next
    (Refinement.identity covers right.2) (Refinement.identity covers right.2)

noncomputable def composeFixedLeft (left : RoofOf(source,target)) :
    Functor (Category(target,finish)) (Category(source,finish)) where
  obj right := composeRoofs covers functional left right
  map {first later} refine' := composeMoves covers cof source target finish functional
    (a := left) (a' := left) (b := first) (b' := later) (Refinement.identity covers left.2) refine'
  map_id right := composeMoves_id covers cof source target finish functional left right
  map_comp first next := composeMoves_comp covers cof source target finish functional
    (Refinement.identity covers left.2) (Refinement.identity covers left.2) first next

/-- The literal pullback construction transports whole paths, in both
    variables, using the strict comparisons on their edges. -/
noncomputable def composePaths {a b : RoofOf(source,target)} {c d : RoofOf(target,finish)}
    (first : Nerve.EdgePath (Category(source,target)) a b) (next : Nerve.EdgePath (Category(target,finish)) c d) :
    Nerve.EdgePath (Category(source,finish)) (composeRoofs covers functional a c) (composeRoofs covers functional b d) :=
  .thenPath (first.map (composeFixedRight covers cof source target finish functional c))
    (next.map (composeFixedLeft covers cof source target finish functional b))

theorem composePaths_homotopy {a b : RoofOf(source,target)} {c d : RoofOf(target,finish)}
    {first otherFirst : Nerve.EdgePath (Category(source,target)) a b}
    {next otherNext : Nerve.EdgePath (Category(target,finish)) c d}
    (sameFirst : Nerve.EdgeHomotopy first otherFirst) (sameNext : Nerve.EdgeHomotopy next otherNext) :
    Nerve.EdgeHomotopy (composePaths covers cof source target finish functional first next)
      (composePaths covers cof source target finish functional otherFirst otherNext) :=
  (Nerve.EdgeHomotopy.after (next.map (composeFixedLeft covers cof source target finish functional b))
    (sameFirst.map (composeFixedRight covers cof source target finish functional c))).trans
  (Nerve.EdgeHomotopy.before (otherFirst.map (composeFixedRight covers cof source target finish functional c))
    (sameNext.map (composeFixedLeft covers cof source target finish functional b)))

/-- Composition of nerve components is induced by literal roof
    pullback and its path action, independently of either representative. -/
noncomputable def composeComponents (first : Nerve.Components (Category(source,target)))
    (next : Nerve.Components (Category(target,finish))) : Nerve.Components (Category(source,finish)) := by
  refine Quot.lift (fun left => Nerve.Components.map (composeFixedLeft covers cof source target finish functional left) next) ?_ first
  intro left right connected
  obtain ⟨path⟩ := connected
  induction next using Quot.ind with
  | mk original =>
    apply Quot.sound
    exact ⟨path.map (composeFixedRight covers cof source target finish functional original)⟩

theorem wholeClassOf_compose (first : Nerve.Components (Category(source,target)))
    (next : Nerve.Components (Category(target,finish))) :
    wholeClassOf covers cof source finish (composeComponents covers cof source target finish (functional := functional) first next) =
      composeClasses covers functional (wholeClassOf covers cof source target first) (wholeClassOf covers cof target finish next) := by
  induction first using Quot.ind
  induction next using Quot.ind
  rfl

/-- Viewed at the fixed source and target models, the component
    composition is the ordinary localization's composition. -/
theorem component_comp_recovers (first : ClassOf(source,target)) (next : ClassOf(target,finish)) :
    composeComponents covers cof source target finish (functional := functional)
        (componentOfWholeClass covers cof source target first) (componentOfWholeClass covers cof target finish next) =
      componentOfWholeClass covers cof source finish (composeClasses covers functional first next) := by
  induction first using Quot.ind
  induction next using Quot.ind
  rfl

end Composition

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
