import CubicalReflectedTelescope

namespace NatCubical.Glue.Sections.NeutralSpines.DimensionCode

open BoundSides (CubeSub Dimension)

def presheaf : Presheaf.{0} where
  At := DimensionCode
  restrict code sub := code.pull sub
  identity := pull_identity
  compose := pull_compose
  congruent := by
    intro d e code first next same
    exact code.pull_congruent same

theorem ofExpression_eval (expression : Dimension d) (valuation : CCHMGeometry.Literal → Bool) :
    (ofExpression expression).val.erase.eval valuation = expression.erase.eval valuation := by
  have preserved := DimensionDescent.normalize_sound .top expression CubeSub.identity
    (show (Extent.formula (.top : Dimension d)).holds CubeSub.identity from rfl) valuation
  rw [Dimension.subst_identity, Dimension.subst_identity] at preserved
  exact preserved

/-- Recover the canonical dimension syntax from the represented
De Morgan element, without choosing an arbitrary representative. -/
def fromInterval : Map (representable 1) presheaf where
  apply value := Quot.lift
    (fun sub => ofExpression (sub 0))
    (fun _ _ same => Subtype.ext (DimensionDescent.normalize_congruent
      (fun {_e} sub _ value => (same.after sub) 0 value)))
    value
  natural value sub := by
    induction value using Quot.ind with
    | mk name =>
      exact ofExpression_pull (name 0) sub

end NatCubical.Glue.Sections.NeutralSpines.DimensionCode

namespace NatCubical.Glue.Sections.ReflectedTelescope.Telescope

open BoundSides (CubeSub Dimension)
open NeutralSpines (DimensionCode)

def dimensionCount : Telescope context count → Nat
  | .empty _ => 0
  | .term earlier _ => earlier.dimensionCount
  | .dimension earlier => earlier.dimensionCount + 1
  | .face earlier _ => earlier.dimensionCount

/-- Dimension indices count dimension binders alone. Term and face
extensions preserve those indices and project to the earlier sites. -/
def dimensionProjection : {context : Presheaf.{0}} → {count : Nat} →
    (telescope : Telescope context count) → Fin telescope.dimensionCount → Map context (representable 1)
  | _, _, .empty _, index => Fin.elim0 index
  | _, _, .term earlier type, index => type.family.projection.thenMap (earlier.dimensionProjection index)
  | _, _, .dimension earlier, index => Fin.cases
    ⟨Prod.snd, fun _ _ => rfl⟩ (fun old => (forgetDimension _).thenMap (earlier.dimensionProjection old)) index
  | _, _, .face earlier guard, index => (forgetFace guard).thenMap (earlier.dimensionProjection index)

def quoteDimension (telescope : Telescope context count) (environment : context.At d)
    (index : Fin telescope.dimensionCount) : DimensionCode d :=
  ((telescope.dimensionProjection index).thenMap DimensionCode.fromInterval).apply environment

theorem quoteDimension_natural (telescope : Telescope context count) (environment : context.At d)
    (index : Fin telescope.dimensionCount) (sub : CubeSub d e) :
    (telescope.quoteDimension environment index).pull sub =
      telescope.quoteDimension (context.restrict environment sub) index :=
  ((telescope.dimensionProjection index).thenMap DimensionCode.fromInterval).natural environment sub

def dimensionSub (telescope : Telescope context count) (environment : context.At d) :
    CubeSub telescope.dimensionCount d :=
  fun index => (telescope.quoteDimension environment index).val

def quoteExpression (telescope : Telescope context count) (environment : context.At d)
    (expression : Dimension telescope.dimensionCount) : DimensionCode d :=
  DimensionCode.ofExpression (expression.subst (telescope.dimensionSub environment))

theorem dimensionSub_natural (telescope : Telescope context count) (environment : context.At d) (sub : CubeSub d e) :
    CubeEquivalent (telescope.dimensionSub (context.restrict environment sub))
      ((telescope.dimensionSub environment).thenDo sub) := by
  intro index valuation
  have same := (telescope.quoteDimension_natural environment index sub).symm
  exact (congrArg (fun code : DimensionCode e => code.val.erase.eval valuation) same).trans
    (DimensionCode.ofExpression_eval ((telescope.dimensionSub environment index).subst sub) valuation)

/-- Instantiating a scoped dimension expression gives the same literal
code before and after a signed geometric substitution. -/
theorem quoteExpression_natural (telescope : Telescope context count) (environment : context.At d)
    (expression : Dimension telescope.dimensionCount) (sub : CubeSub d e) :
    (telescope.quoteExpression environment expression).pull sub =
      telescope.quoteExpression (context.restrict environment sub) expression := by
  refine (DimensionCode.ofExpression_pull _ sub).trans ?_
  apply Subtype.ext
  change DimensionDescent.normalize .top ((expression.subst (telescope.dimensionSub environment)).subst sub) =
    DimensionDescent.normalize .top (expression.subst (telescope.dimensionSub (context.restrict environment sub)))
  rw [expression.subst_compose]
  apply DimensionDescent.normalize_congruent
  intro f after _ valuation
  let word : CubeSub 1 telescope.dimensionCount := fun _ => expression
  exact (((telescope.dimensionSub_natural environment sub).before word).after after) 0 valuation |>.symm

private theorem quotedFace_holds (telescope : Telescope context count) (environment : context.At d)
    (expression : Dimension telescope.dimensionCount) (sub : CubeSub d e) :
    (telescope.quoteExpression (context.restrict environment sub) expression).val.erase.holds [] = true ↔
      (Extent.formula (telescope.quoteExpression environment expression).val).holds sub := by
  rw [← telescope.quoteExpression_natural environment expression sub, Extent.formula_holds]
  change ((DimensionCode.ofExpression ((telescope.quoteExpression environment expression).val.subst sub)).val.erase.eval
    ([].contains : CCHMGeometry.Literal → Bool) = true) ↔ _
  rw [DimensionCode.ofExpression_eval]
  rfl

/-- An actual face classifier made from a scoped expression in the
dimension part of the mixed telescope. -/
def faceOfExpression (telescope : Telescope context count) (expression : Dimension telescope.dimensionCount) :
    Face context where
  holds environment := (telescope.quoteExpression environment expression).val.erase.holds [] = true
  stable {d e} {environment} active sub := by
    have atId : (Extent.formula (telescope.quoteExpression environment expression).val).holds CubeSub.identity := by
      rw [Extent.formula_holds, BoundSides.Dimension.subst_identity]
      exact active
    exact (quotedFace_holds telescope environment expression sub).mpr
      ((cube_left_identity sub) ▸ ((Extent.formula _).stable atId sub))

def faceOfExpression_test (telescope : Telescope context count) (expression : Dimension telescope.dimensionCount) :
    (telescope.faceOfExpression expression).Test where
  exposed environment := (telescope.quoteExpression environment expression).val.erase.holds []
  exposed_iff _ := Iff.rfl

theorem faceOfExpression_presentation (telescope : Telescope context count) (environment : context.At d)
    (expression : Dimension telescope.dimensionCount) :
    Extent.atParameter (telescope.faceOfExpression expression) environment =
      Extent.formula (telescope.quoteExpression environment expression).val :=
  Extent.ext_holds (fun sub => quotedFace_holds telescope environment expression sub)

end NatCubical.Glue.Sections.ReflectedTelescope.Telescope

namespace NatCubical.Glue.Sections.ReflectedTelescope

open BoundSides (CubeSub Dimension)

structure AcceptedFace {context : Presheaf.{0}} {d : Nat} (telescope : Telescope context count)
    (environment : context.At d) (expression : Dimension telescope.dimensionCount) where
  active : (telescope.faceOfExpression expression).holds environment
  assignment : Assignment (.face telescope (telescope.faceOfExpression expression)) ⟨environment, active⟩

def checkFaceExtension {context : Presheaf.{0}} {d : Nat} {telescope : Telescope context count}
    {environment : context.At d} (earlier : Assignment telescope environment)
    (expression : Dimension telescope.dimensionCount) : Option (AcceptedFace telescope environment expression) :=
  let test := telescope.faceOfExpression_test expression
  if h : test.exposed environment = true then
    let active := (test.exposed_iff environment).mp h
    some ⟨active, .face (guard := telescope.faceOfExpression expression) earlier active⟩
  else none

theorem checkFaceExtension_iff {context : Presheaf.{0}} {d : Nat} {telescope : Telescope context count}
    {environment : context.At d} (earlier : Assignment telescope environment) (expression : Dimension telescope.dimensionCount) :
    (checkFaceExtension earlier expression).isSome = true ↔ (telescope.faceOfExpression expression).holds environment := by
  rw [← (telescope.faceOfExpression_test expression).exposed_iff environment]
  unfold checkFaceExtension
  dsimp only
  split <;> simp [*]

theorem checkFaceExtension_pull {context : Presheaf.{0}} {d : Nat} {telescope : Telescope context count}
    {environment : context.At d} (earlier : Assignment telescope environment) (expression : Dimension telescope.dimensionCount)
    (sub : CubeSub d e) (accepted : (checkFaceExtension earlier expression).isSome = true) :
    (checkFaceExtension (earlier.pull sub) expression).isSome = true :=
  (checkFaceExtension_iff (earlier.pull sub) expression).mpr
    ((telescope.faceOfExpression expression).stable ((checkFaceExtension_iff earlier expression).mp accepted) sub)

namespace GeometryExample

open PresheafNat (terminal fibrantNat)

private def natural : Telescope fibrantNat.family.total 1 :=
  .term (.empty terminal) fibrantNat

private def mixedScope : Telescope (Russell.UATransport.intervalProduct fibrantNat.family.total) 1 :=
  .dimension natural

private def expression : Dimension mixedScope.dimensionCount := .literal (show Fin 1 from 0) true
private def numeral : Assignment natural (d := 1) ⟨(), (3 : Nat)⟩ :=
  .term (type := fibrantNat) (.parameters (.atom ⟨(), rfl⟩)) (.atom ⟨(3 : Nat), rfl⟩)

private def environment : Assignment mixedScope ((⟨(), (3 : Nat)⟩ : fibrantNat.family.total.At 1), genericCube 1) :=
  .dimension numeral (.atom ⟨genericCube 1, rfl⟩)

private def reverseName : CubeSub 1 1 := fun name => .literal name false

#guard !(checkFaceExtension environment expression).isSome
#guard (checkFaceExtension (environment.pull (CubeSub.close true)) expression).isSome
#guard !(checkFaceExtension (environment.pull (reverseName.thenDo (CubeSub.close true))) expression).isSome
#guard (checkFaceExtension (environment.pull (reverseName.thenDo (CubeSub.close false))) expression).isSome

end GeometryExample
end NatCubical.Glue.Sections.ReflectedTelescope
