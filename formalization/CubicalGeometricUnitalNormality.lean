import CubicalUnitalWrittenCanonicalCompiler

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open Lexical (SubstitutionContext)
open LexicalSubstitution (Geometry)
open SimpleFunctions (ReductionPath)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}

/-- The exact typed obstruction to retaining an outer cut. Arbitrary
written coordinates are allowed, but the telescope, declarations, and
interpreted substitution must be those of its identity cut. -/
inductive IsGeometricUnit : SubstitutionContext → Prop where
  | checked {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} (decls : VariableDeclarations s)
      {written : LexicalSubstitution n s.dimensionCount n s.dimensionCount}
      (geometry : Geometry s s written) (identity : geometry.map = Map.identityMap c) :
      IsGeometricUnit (recodeCut (identityCutContext decls) written geometry)

/-- Test whether the immediate constructor is a geometric identity cut. -/
def CanEraseGeometricRoot : {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} →
    {decls : VariableDeclarations s} → CutSource s decls → Prop
  | _, _, _, _, .cut change _ => IsGeometricUnit change
  | _, _, _, _, _ => False

/-- At the root only a detected geometric identity or an actual typed
pair of adjacent cuts can contract. -/
theorem geometricRoot_exists_iff (written : CutSource s decls) :
    (∃ next, GeometricUnitalCut written next) ↔ CanEraseGeometricRoot written ∨ (readStagedCuts written).isSome = true := by
  constructor
  · rintro ⟨_, moved⟩
    cases moved with
    | erase geometry identity body => exact Or.inl (.checked _ geometry identity)
    | fuse target decls geometry body => exact Or.inr rfl
  · rintro (unit | staged)
    · cases written with
      | cut change child =>
        change IsGeometricUnit change at unit
        cases unit with
        | checked decls geometry identity => exact ⟨_, .erase geometry identity child⟩
      | _ => exact unit.elim
    · cases seen : readStagedCuts written with
      | none => simp only [seen, Option.isSome_none, Bool.false_eq_true] at staged
      | some view =>
        cases view with
        | checked inner target variables geometry child => exact ⟨_, .fuse s decls geometry child⟩

/-- A finite syntax traversal for geometric normality. It tests two
conditions at each cut and visits every written premise, including
every dependent Kan wall in its actual indexed type. -/
def GeometricNormal : {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} →
    {decls : VariableDeclarations s} → CutSource s decls → Prop
  | _, _, _, _, .cut change child => ¬ IsGeometricUnit change ∧
      readStagedCuts (.cut change child) = none ∧ GeometricNormal child
  | _, _, _, _, .ascribeBuilt _ child | _, _, _, _, .ascribeBuiltCode _ child
  | _, _, _, _, .lambda _ child | _, _, _, _, .first child | _, _, _, _, .second child
  | _, _, _, _, .pathAbstract child | _, _, _, _, .pathApply child _ | _, _, _, _, .unglue child => GeometricNormal child
  | _, _, _, _, .apply left right | _, _, _, _, .pair _ _ left right
  | _, _, _, _, .glue _ left right => GeometricNormal left ∧ GeometricNormal right
  | _, _, _, _, .pathAt _ low high child => GeometricNormal low ∧ GeometricNormal high ∧ GeometricNormal child
  | _, _, _, _, .compose _ cap _ walls => GeometricNormal cap ∧ ∀ i, GeometricNormal (walls i)
  | _, _, _, _, _ => True

private theorem GeometricNormal.noRoot {first next : CutSource s decls}
    (normal : GeometricNormal first) (move : GeometricUnitalCut first next) : False := by
  have enabled := (geometricRoot_exists_iff first).mp ⟨next, move⟩
  cases first with
  | cut change child =>
    rcases enabled with erases | fuses
    · exact normal.1 erases
    · rw [normal.2.1] at fuses
      cases fuses
  | _ => cases enabled with
    | inl impossible => exact impossible
    | inr impossible => cases impossible

private theorem GeometricNormal.noStep {first next : CutSource s decls} (move : ContextStep geometricUnitalRoots first next) :
    GeometricNormal first → False := by
  induction move with
  | root moved => exact fun normal => normal.noRoot moved
  | cut change step ih => exact fun normal => ih normal.2.2
  | applyFn _ _ ih | pairLeft _ _ _ _ ih | glueBase _ _ _ ih | composeCap _ _ _ _ ih =>
    exact fun normal => ih normal.1
  | applyArg _ _ ih | pairRight _ _ _ _ ih | gluePart _ _ _ ih => exact fun normal => ih normal.2
  | pathLower _ _ _ _ ih => exact fun normal => ih normal.1
  | pathUpper _ _ _ _ ih => exact fun normal => ih normal.2.1
  | pathBody _ _ _ _ ih => exact fun normal => ih normal.2.2
  | composeWall _ _ _ index _ _ ih => exact fun normal => ih (normal.2 index)
  | _ => assumption

private theorem GeometricNormal.of_noStep (written : CutSource s decls) (normal : ∀ next, ¬ ContextStep geometricUnitalRoots written next) :
    GeometricNormal written := by
  induction written with
  | ascribeBuilt type body ih => exact ih (fun next edge => normal _ (.ascribeBuilt type edge))
  | ascribeBuiltCode code body ih => exact ih (fun next edge => normal _ (.ascribeBuiltCode code edge))
  | cut change body ih =>
    have noRoot : ¬ (CanEraseGeometricRoot (.cut change body) ∨ (readStagedCuts (.cut change body)).isSome = true) := by
      intro enabled
      obtain ⟨next, moved⟩ := (geometricRoot_exists_iff (.cut change body)).mpr enabled
      exact normal next (.root moved)
    refine ⟨fun unit => noRoot (.inl unit), ?_, ih (fun next edge => normal _ (.cut change edge))⟩
    cases found : readStagedCuts (.cut change body) with
    | none => rfl
    | some witness => exact (noRoot (.inr (by rw [found]; rfl))).elim
  | lambda head body ih => exact ih (fun _ edge => normal _ (.lambda head edge))
  | apply function argument fnIH argIH =>
    exact ⟨fnIH (fun _ edge => normal _ (.applyFn argument edge)), argIH (fun _ edge => normal _ (.applyArg function edge))⟩
  | pair head tail left right leftIH rightIH =>
    exact ⟨leftIH (fun _ edge => normal _ (.pairLeft head tail right edge)),
      rightIH (fun _ edge => normal _ (.pairRight head tail left edge))⟩
  | first body ih => exact ih (fun _ edge => normal _ (.first edge))
  | second body ih => exact ih (fun _ edge => normal _ (.second edge))
  | pathAbstract body ih => exact ih (fun _ edge => normal _ (.pathAbstract edge))
  | pathAt family low high body lowIH highIH bodyIH =>
    exact ⟨lowIH (fun _ edge => normal _ (.pathLower family high body edge)),
      highIH (fun _ edge => normal _ (.pathUpper family low body edge)),
      bodyIH (fun _ edge => normal _ (.pathBody family low high edge))⟩
  | pathApply body position ih => exact ih (fun _ edge => normal _ (.pathApply position edge))
  | glue formed base part baseIH partIH =>
    exact ⟨baseIH (fun _ edge => normal _ (.glueBase formed part edge)),
      partIH (fun _ edge => normal _ (.gluePart formed base edge))⟩
  | unglue body ih => exact ih (fun _ edge => normal _ (.unglue edge))
  | compose family cap guards walls capIH wallIH =>
    refine ⟨capIH (fun _ edge => normal _ (.composeCap family guards walls edge)), ?_⟩
    intro i
    apply wallIH i
    intro changed move
    apply normal (.compose family cap guards (replaceWall guards walls i changed))
    apply ContextStep.composeWall family cap guards i
    · simpa [replaceWall] using move
    · intro row off
      simp only [replaceWall, dite_eq_right off]
  | _ => exact True.intro

/-- The finite summary characterizes the actual canonical class,
with arbitrary nonunit cuts allowed at positions where fusion is absent. -/
theorem canonicalUnital_fixed_iff_geometricNormal (written : CutSource s decls) :
    canonicalUnitalClass (scriptClass written) = scriptClass written ↔ GeometricNormal written := by
  constructor
  · intro fixed
    apply GeometricNormal.of_noStep
    apply (unitalClass_terminal_iff_noGeometricStep written).mp
    rw [← fixed]
    exact canonicalUnitalClass_terminal _
  · intro normal
    symm
    apply canonicalUnitalClass_unique (.refl _)
    exact (unitalClass_terminal_iff_noGeometricStep written).mpr (fun _ edge => normal.noStep edge)

/-- A surrounding cut preserves the canonical representative exactly
when it is neither a geometric identity nor immediately adjacent to
another cut, and its body was already canonical. -/
theorem canonicalUnital_cut_fixed_iff (change : SubstitutionContext)
    (body : CutSource change.source change.sourceDecls) :
    canonicalUnitalClass (scriptClass (.cut change body)) = scriptClass (.cut change body) ↔
      ¬ IsGeometricUnit change ∧ readStagedCuts (.cut change body) = none ∧
      canonicalUnitalClass (scriptClass body) = scriptClass body := by
  rw [canonicalUnital_fixed_iff_geometricNormal, canonicalUnital_fixed_iff_geometricNormal]
  rfl

/-- Inspect only the immediate constructor. This test ignores cuts
inside applications, binders, annotations, and other noncut heads. -/
def startsWithCut : {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} →
    {decls : VariableDeclarations s} → CutSource s decls → Bool
  | _, _, _, _, .cut _ _ => true
  | _, _, _, _, _ => false

theorem readStagedCuts_cut_isSome (change : SubstitutionContext) (body : CutSource change.source change.sourceDecls) :
    (readStagedCuts (.cut change body)).isSome = body.startsWithCut := by
  cases change with
  | mk source target written geometry sourceDecls targetDecls => cases body <;> rfl

/-- In a surrounding cut, the extra adjacency check consults only the
body's immediate constructor. A nonunit cut can surround a canonical
body containing other cuts deeper inside its logical rules. -/
theorem canonicalUnital_cut_fixed_iff_head (change : SubstitutionContext)
    (body : CutSource change.source change.sourceDecls) :
    canonicalUnitalClass (scriptClass (.cut change body)) = scriptClass (.cut change body) ↔
      ¬ IsGeometricUnit change ∧ body.startsWithCut = false ∧
      canonicalUnitalClass (scriptClass body) = scriptClass body := by
  rw [canonicalUnital_cut_fixed_iff, ← readStagedCuts_cut_isSome change body]
  cases readStagedCuts (.cut change body) <;> simp

/-- Direct criterion for moving a checked step under an outer nonunit
cut while keeping both written endpoints canonical. It can also be
used when their bodies have internal cuts below noncut constructors. -/
theorem ContextStep.cut_preserves_canonical_endpoints {rule : RootRelation} {change : SubstitutionContext}
    {first next : CutSource change.source change.sourceDecls} (move : ContextStep rule first next)
    (nonunit : ¬ IsGeometricUnit change) (firstHead : first.startsWithCut = false) (nextHead : next.startsWithCut = false)
    (firstFixed : canonicalUnitalClass (scriptClass first) = scriptClass first)
    (nextFixed : canonicalUnitalClass (scriptClass next) = scriptClass next) :
    ContextStep rule (.cut change first) (.cut change next) ∧
      canonicalUnitalClass (scriptClass (.cut change first)) = scriptClass (.cut change first) ∧
      canonicalUnitalClass (scriptClass (.cut change next)) = scriptClass (.cut change next) :=
  ⟨.cut change move, (canonicalUnital_cut_fixed_iff_head change first).mpr ⟨nonunit, firstHead, firstFixed⟩,
    (canonicalUnital_cut_fixed_iff_head change next).mpr ⟨nonunit, nextHead, nextFixed⟩⟩

theorem IsGeometricUnit.widths {change : SubstitutionContext} (unit : IsGeometricUnit change) :
    change.n = change.m ∧ change.source.dimensionCount = change.target.dimensionCount := by
  cases unit
  exact ⟨rfl, rfl⟩

/-- A canonical body can itself be a cut. In that case an enclosing
nonunit cut is still not canonical: the literal adjacent fusion fires. -/
theorem canonicalUnital_staged_ne_literal {first : SubstitutionContext}
    (target : Telescope c n) (variables : VariableDeclarations target)
    {written : LexicalSubstitution first.m first.target.dimensionCount n target.dimensionCount}
    (geometry : Geometry first.target target written) (body : CutSource first.source first.sourceDecls) :
    canonicalUnitalClass (scriptClass (stagedCuts target variables geometry body)) ≠
      scriptClass (stagedCuts target variables geometry body) := by
  intro fixed
  have normal := (canonicalUnital_fixed_iff_geometricNormal _).mp fixed
  exact normal.noRoot (.fuse target variables geometry body)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
