import CubicalSignatureLocalizedRoofRefinements

namespace NatCubical.Glue.Sections.SignatureLocalizedRoofWordDescent

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle HypercoverSystem)
open RoofLocalization (Functor Inverse)
open RoofNerves
open GuardedCarrierReflection
open LocalizedEquivalence (fullImage includeFullImage)
open SignatureLocalizedRoofRefinements (originalAmbient original_ext)
open SignatureHypercoverSpanComposition (graph)

universe u v x y

noncomputable section

variable {S : SortCategory.{u,v}} {C : SortCategory.{x,y}} (present : Functor S C)
  (marked : ∀ {X Y}, C.Hom X Y → Prop) (system : HypercoverSystem marked)
  (weak : ∀ {X Y}, S.Hom X Y → Prop)

abbrev AmbientImage := fullImage (C := Localization.category marked) present.obj

abbrev Roof (X Y : S.Obj) := Cocycle marked (present.obj X) (present.obj Y)

def postcompose {X Y Z : S.Obj} (roof : Roof present marked X Y) (arrow : S.Hom Y Z) : Roof present marked X Z :=
  ⟨roof.apex, roof.left, C.thenDo roof.right (present.map arrow), roof.cover⟩

/-- To reflect equality of arbitrary source words it suffices to
    normalize ambient roofs compatibly with their strict refinements,
    the identity roofs, and postcomposition by original source arrows. -/
structure Normalization where
  read : ∀ {X Y : S.Obj}, Roof present marked X Y → (Localization.category weak).Hom X Y
  refine : ∀ {X Y : S.Obj} {first next : Roof present marked X Y},
    Cocycle.Refinement marked first next → read first = read next
  unit : ∀ X : S.Obj, read (graph system (C.id (present.obj X))) = (Localization.category weak).id X
  post : ∀ {X Y Z : S.Obj} (roof : Roof present marked X Y) (arrow : S.Hom Y Z),
    read (postcompose present marked roof arrow) =
      (Localization.category weak).thenDo (read roof) ((Localization.includeMaps weak).map arrow)

section RoofReading

variable (read : ∀ {X Y : S.Obj}, Roof present marked X Y → (Localization.category weak).Hom X Y)
  (refine : ∀ {X Y : S.Obj} {first next : Roof present marked X Y},
    Cocycle.Refinement marked first next → read first = read next)

include refine in
private theorem read_path {X Y : S.Obj}
    {first next : (Cocycle.category marked (present.obj X) (present.obj Y)).Obj}
    (path : Nerve.EdgePath (Cocycle.category marked (present.obj X) (present.obj Y)) first next) :
    read first = read next := by
  induction path with
  | constant _ => rfl
  | edge move => exact refine move
  | backward move => exact (refine move).symm
  | thenPath _ _ first next => exact first.trans next

include system refine in
theorem read_equal {X Y : S.Obj} {first next : Roof present marked X Y}
    (equal : Localization.fraction marked first = Localization.fraction marked next) :
    read first = read next :=
  let steps := (Localization.fraction_eq_iff marked system first next).mp equal
  Nonempty.elim steps (read_path present marked weak read refine)

end RoofReading

private abbrev representative {X Y : S.Obj} (arrow : (AmbientImage present marked).Hom X Y) : Roof present marked X Y :=
  Classical.choose (Localization.fraction_surjective marked system arrow)

private theorem represents {X Y : S.Obj} (arrow : (AmbientImage present marked).Hom X Y) :
    Localization.fraction marked (representative present marked system arrow) = arrow :=
  Classical.choose_spec (Localization.fraction_surjective marked system arrow)

private theorem identity_reads (X : S.Obj) :
    Localization.fraction marked (graph system (C.id (present.obj X))) = (AmbientImage present marked).id X :=
  let Q := Localization.includeMaps marked
  let L := Localization.category marked
  let unit := Q.map_id (present.obj X)
  let inverse := (Localization.inverts marked (C.id (present.obj X)) (system.identities _)).inv_of_id unit
  (congrArg (fun arrow => L.thenDo arrow (Q.map (C.id (present.obj X)))) inverse).trans
    ((L.id_then _).trans unit)

theorem postcompose_reads {X Y Z : S.Obj} (roof : Roof present marked X Y) (arrow : S.Hom Y Z) :
    Localization.fraction marked (postcompose present marked roof arrow) = (AmbientImage present marked).thenDo
      (Localization.fraction marked roof) ((Localization.includeMaps marked).map (present.map arrow)) :=
  let Q := Localization.includeMaps marked
  let L := Localization.category marked
  let inverse := (Localization.inverts marked roof.left roof.cover).inv
  (congrArg (L.thenDo inverse) (Q.map_comp roof.right (present.map arrow))).trans
    (L.assoc _ _ _).symm

/-- An ambient-correct selected roof representative restricts the
    postcomposition test to roofs already presented by source models. -/
def fromSelected
    (choose : ∀ {X Y : S.Obj}, Roof present marked X Y → Cocycle weak X Y)
    (mapRoof : ∀ {X Y : S.Obj}, Cocycle weak X Y → Roof present marked X Y)
    (representsSelected : ∀ {X Y : S.Obj} (roof : Roof present marked X Y),
      Localization.fraction marked (mapRoof (choose roof)) = Localization.fraction marked roof)
    (refine : ∀ {X Y : S.Obj} {first next : Roof present marked X Y},
      Cocycle.Refinement marked first next →
      Localization.fraction weak (choose first) = Localization.fraction weak (choose next))
    (unit : ∀ X : S.Obj, Localization.fraction weak (choose (graph system (C.id (present.obj X)))) =
      (Localization.category weak).id X)
    (post : ∀ {X Y Z : S.Obj} (roof : Cocycle weak X Y) (arrow : S.Hom Y Z),
      Localization.fraction weak (choose (postcompose present marked (mapRoof roof) arrow)) =
        (Localization.category weak).thenDo (Localization.fraction weak (choose (mapRoof roof)))
          ((Localization.includeMaps weak).map arrow)) :
    Normalization present marked system weak where
  read roof := Localization.fraction weak (choose roof)
  refine := refine
  unit := unit
  post roof arrow := by
    let read {X Y : S.Obj} (roof : Roof present marked X Y) := Localization.fraction weak (choose roof)
    let selected := mapRoof (choose roof)
    have before : read roof = read selected :=
      read_equal present marked system weak read refine (representsSelected roof).symm
    have after : read (postcompose present marked roof arrow) = read (postcompose present marked selected arrow) :=
      read_equal present marked system weak read refine ((postcompose_reads present marked roof arrow).trans
        ((congrArg (fun f => (AmbientImage present marked).thenDo f ((Localization.includeMaps marked).map (present.map arrow)))
          (representsSelected roof).symm).trans (postcompose_reads present marked selected arrow).symm))
    exact after.trans ((post (choose roof) arrow).trans
      (congrArg (fun f => (Localization.category weak).thenDo f ((Localization.includeMaps weak).map arrow)) before.symm))

variable (normal : Normalization present marked system weak)

def restore {X Y : S.Obj} (arrow : (AmbientImage present marked).Hom X Y) : (Localization.category weak).Hom X Y :=
  normal.read (representative present marked system arrow)

theorem restore_reads {X Y : S.Obj} (roof : Roof present marked X Y) :
    restore present marked system weak normal (Localization.fraction marked roof) = normal.read roof :=
  read_equal present marked system weak normal.read normal.refine
    (represents present marked system (Localization.fraction marked roof))

private theorem restore_identity (X : S.Obj) :
    restore present marked system weak normal ((AmbientImage present marked).id X) = (Localization.category weak).id X :=
  (congrArg (restore present marked system weak normal) (identity_reads present marked system X).symm).trans
    ((restore_reads present marked system weak normal _).trans (normal.unit X))

private theorem action_send {A B T : S.Obj} (prior : (AmbientImage present marked).Hom T A) (arrow : S.Hom A B) :
    restore present marked system weak normal ((AmbientImage present marked).thenDo prior
       ((Localization.includeMaps marked).map (present.map arrow))) =
      (Localization.category weak).thenDo (restore present marked system weak normal prior) ((Localization.includeMaps weak).map arrow) := by
  let roof := representative present marked system prior
  have selected := (postcompose_reads present marked roof arrow).trans
    (congrArg (fun map => (AmbientImage present marked).thenDo map ((Localization.includeMaps marked).map (present.map arrow)))
      (represents present marked system prior))
  exact (congrArg (restore present marked system weak normal) selected.symm).trans
    ((restore_reads present marked system weak normal _).trans (normal.post roof arrow))

variable (agrees : ∀ {X Y : S.Obj} (f : S.Hom X Y), marked (present.map f) ↔ weak f)

private abbrev ambient := originalAmbient present marked weak agrees

private theorem action_undo {A B T : S.Obj} (prior : (AmbientImage present marked).Hom T B) (arrow : S.Hom A B)
    (cert : weak arrow) :
    restore present marked system weak normal ((AmbientImage present marked).thenDo prior
      ((ambient present marked weak agrees).map (Localization.inverts weak arrow cert).inv)) =
      (Localization.category weak).thenDo (restore present marked system weak normal prior) (Localization.inverts weak arrow cert).inv := by
  let C' := AmbientImage present marked
  let S' := Localization.category weak
  let fa := ambient present marked weak agrees
  let selectedInverse := Localization.inverts weak arrow cert
  let test := C'.thenDo prior (fa.map selectedInverse.inv)
  have ambientCancel : C'.thenDo test ((Localization.includeMaps marked).map (present.map arrow)) = prior :=
    (C'.assoc _ _ _).trans ((congrArg (C'.thenDo prior) (mapInverse fa selectedInverse).inv_forward).trans (C'.then_id _))
  apply Inverse.cancel_right selectedInverse
  exact (action_send present marked system weak normal test arrow).symm.trans
    ((congrArg (restore present marked system weak normal) ambientCancel).trans
      ((S'.assoc _ _ _).trans ((congrArg (S'.thenDo (restore present marked system weak normal prior)) selectedInverse.inv_forward).trans
        (S'.then_id _))).symm)

private theorem action_word {A B : S.Obj} (word : Localization.Word weak A B) :
    ∀ {T : S.Obj} (prior : (AmbientImage present marked).Hom T A),
      restore present marked system weak normal ((AmbientImage present marked).thenDo prior
        ((ambient present marked weak agrees).map (Localization.read weak word))) =
      (Localization.category weak).thenDo (restore present marked system weak normal prior) (Localization.read weak word) := by
  let C' := AmbientImage present marked
  let S' := Localization.category weak
  let fa := ambient present marked weak agrees
  induction word with
  | id A =>
    intro T prior
    exact (congrArg (fun map => restore present marked system weak normal (C'.thenDo prior map)) (fa.map_id A)).trans
      ((congrArg (restore present marked system weak normal) (C'.then_id prior)).trans (S'.then_id _).symm)
  | send f =>
    intro T prior
    exact action_send present marked system weak normal prior f
  | undo f cert =>
    intro T prior
    exact action_undo present marked system weak normal agrees prior f cert
  | append first next firstAction nextAction =>
    intro T prior
    have comp := fa.map_comp (Localization.read weak first) (Localization.read weak next)
    exact (congrArg (fun map => restore present marked system weak normal (C'.thenDo prior map)) comp).trans
      ((congrArg (restore present marked system weak normal) (C'.assoc _ _ _).symm).trans
        ((nextAction (C'.thenDo prior (fa.map (Localization.read weak first)))).trans
          ((congrArg (fun front => S'.thenDo front (Localization.read weak next)) (firstAction prior)).trans
            (S'.assoc _ _ _))))

/-- Every actual source word is recovered, including arbitrary
    compositions of designated inverse generators. -/
theorem restores_source {X Y : S.Obj} (arrow : (Localization.category weak).Hom X Y) :
    restore present marked system weak normal ((ambient present marked weak agrees).map arrow) = arrow := by
  obtain ⟨word, rfl⟩ := Quotient.exists_rep arrow
  let C' := AmbientImage present marked
  let S' := Localization.category weak
  let Q := restore present marked system weak normal (X := X) (Y := Y)
  exact (congrArg Q (C'.id_then ((ambient present marked weak agrees).map (Localization.read weak word))).symm).trans
    ((action_word present marked system weak normal agrees word (C'.id X)).trans
      ((congrArg (fun arrow => S'.thenDo arrow (Localization.read weak word)) (restore_identity present marked system weak normal X)).trans
        (S'.id_then _)))

include normal in
/-- The graph action of roof normalization reflects equality of
    arbitrary inherited localized arrows. -/
theorem faithful {X Y : S.Obj} {f g : (Localization.category weak).Hom X Y}
    (same : (ambient present marked weak agrees).map f = (ambient present marked weak agrees).map g) : f = g :=
  (restores_source present marked system weak normal agrees f).symm.trans
    ((congrArg (restore present marked system weak normal) same).trans (restores_source present marked system weak normal agrees g))

include normal agrees in
/-- The graph action applies to the original functor into an explicitly
    named geometric image, including when its chosen names are given
    by a separate native presentation. -/
theorem image_faithful (names : S.Obj → C.Obj)
    (image : Functor (Localization.category weak)
      (fullImage (C := Localization.category marked) names))
    (onGraph : ((Localization.includeMaps weak).comp image).comp
      (includeFullImage (C := Localization.category marked) names) =
      present.comp (Localization.includeMaps marked))
    {X Y : S.Obj} {f g : (Localization.category weak).Hom X Y}
    (same : image.map f = image.map g) : f = g := by
  let projected := image.comp (includeFullImage (C := Localization.category marked) names)
  have agreesOnWords : projected = originalAmbient present marked weak agrees :=
    original_ext present marked weak agrees projected onGraph
  have atWords (F : Functor (Localization.category weak) (Localization.category marked))
      (read : F = originalAmbient present marked weak agrees) (equal : F.map f = F.map g) : f = g := by
    subst F
    exact faithful present marked system weak normal agrees equal
  exact atWords projected agreesOnWords same

end
end NatCubical.Glue.Sections.SignatureLocalizedRoofWordDescent
