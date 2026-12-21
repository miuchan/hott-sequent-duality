import CubicalNativeMixedRussellFormations

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.MixedRussell

open BoundSides (Dimension)
open Lexical (TypeReading)
open Russell.UATransport (intervalProduct)
open WrittenNat (Recognizer)
open MixedNat (rowScope rowForm SystemEvidence systemReading checkSystem checkSystem_exact)

noncomputable section

variable {c : Presheaf.{0}} {n width : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}

section Composition

variable (family : Formation .formation n (scope.dimensionCount + 1))
  (lower : MixedNat.Source .synth n scope.dimensionCount)
  (guards : Fin width → Dimension scope.dimensionCount) (walls : Fin width → MixedNat.Source .synth n (scope.dimensionCount + 1))

private abbrev face (i : Fin width) := (WrittenFace.ofScoped scope (guards i)).interpret.face

/-- The actual ordered Kan box accepts a mixed Russell family, a recursively checked cap, and recursively checked walls. -/
def compose (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope) : Option (SurfaceReading scope) := do
  let ambient ← infer host recognizer scope.dimension decls.dimensionExtension family
  let cap ← MixedNat.run host recognizer scope decls lower .synth
  let sides ← allTable (fun i => MixedNat.run host recognizer (.dimension (.face scope (face guards i)))
    (decls.faceExtension (face guards i)).dimensionExtension (walls i) .synth)
  CutBoundary.compose host.lexical ambient cap ⟨_, fun i => WrittenFace.ofScoped scope (guards i), sides⟩

/-- Formation, cap, each original ordered wall, and the selected native boundary rule are independent premises. -/
inductive Composes (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope) : SurfaceReading scope → Prop where
  | checked {ambient : TypeReading (intervalProduct c)} {cap : SurfaceReading scope}
      {sides : ∀ i, SurfaceReading (.dimension (.face scope (face guards i)))}
      (formed : Forms host recognizer (_decls := decls.dimensionExtension) family ambient)
      (capAt : MixedNat.Derives host recognizer (_decls := decls) lower .synth cap)
      (wallAt : ∀ i, MixedNat.Derives host recognizer (_decls := (decls.faceExtension (face guards i)).dimensionExtension)
        (walls i) .synth (sides i))
      (premises : CutBoundary.KanPremises host.lexical ambient cap ⟨width, fun i => WrittenFace.ofScoped scope (guards i), sides⟩) :
      Composes host recognizer decls premises.result

theorem compose_iff (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope) (result : SurfaceReading scope) :
    compose family lower guards walls host recognizer decls = some result ↔
      Composes family lower guards walls host recognizer decls result := by
  constructor
  · intro accepted
    simp only [compose, Option.bind_eq_bind, Option.bind_eq_some_iff] at accepted
    obtain ⟨ambient, formed, cap, readCap, sides, readSides, resultAt⟩ := accepted
    obtain ⟨premises, rfl⟩ := (CutBoundary.compose_exact _ _ _ _ _).mp resultAt
    exact .checked ((infer_iff _ _ _ _).mp formed) ((MixedNat.run_iff _ _ _ _ _).mp readCap)
      (fun i => (MixedNat.run_iff _ _ _ _ _).mp (allTable_get readSides i)) premises
  · intro derived
    cases derived with
    | @checked ambient cap checkedWalls formed capAt wallAt premises =>
      have sides := allTable_complete _ checkedWalls (fun i =>
        (MixedNat.run_iff host recognizer (scope := .dimension (.face scope (face guards i)))
          (decls := (decls.faceExtension (face guards i)).dimensionExtension) (walls i) .synth (checkedWalls i)).mpr (wallAt i))
      simp only [compose, (infer_iff _ _ _ _).mpr formed, (MixedNat.run_iff _ _ _ _ _).mpr capAt, sides,
        Option.bind_eq_bind, Option.bind_some]
      exact (CutBoundary.compose_exact _ _ _ _ _).mpr ⟨premises, rfl⟩

end Composition

section System

variable (type : Formation .formation n scope.dimensionCount) (guards : Fin width → Dimension scope.dimensionCount)
  (rows : Fin width → MixedNat.Source .check n scope.dimensionCount)

/-- A mixed Russell formation supplies the exact expected type of every recursively checked system branch. -/
def system (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope) : Option (SurfaceReading scope) := do
  let formed ← infer host recognizer scope decls type
  let checked ← allTable (fun i => MixedNat.run host recognizer (rowScope scope (guards i))
    (decls.faceExtension (WrittenFace.ofScoped scope (guards i)).interpret.face) (rows i)
    (.check ⟨⟨_, rowForm formed.expected.form scope (guards i)⟩, none⟩))
  checkSystem formed.expected.form guards checked

inductive Assembles (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope) : SurfaceReading scope → Prop where
  | checked {formed : TypeReading c}
      {selected : ∀ i, SurfaceAt (rowScope scope (guards i)) (rowForm formed.expected.form scope (guards i))}
      (typeAt : Forms host recognizer (_decls := decls) type formed)
      (rowsAt : ∀ i, MixedNat.Derives host recognizer (_decls := decls.faceExtension (WrittenFace.ofScoped scope (guards i)).interpret.face)
        (rows i) (.check ⟨⟨_, rowForm formed.expected.form scope (guards i)⟩, none⟩) (selected i))
      (evidence : SystemEvidence formed.expected.form guards selected) :
      Assembles host recognizer decls (systemReading formed.expected.form guards selected evidence)

theorem system_iff (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope) (result : SurfaceReading scope) :
    system type guards rows host recognizer decls = some result ↔ Assembles type guards rows host recognizer decls result := by
  constructor
  · intro accepted
    simp only [system, Option.bind_eq_bind, Option.bind_eq_some_iff] at accepted
    obtain ⟨formed, formedAt, selected, selectedAt, resultAt⟩ := accepted
    obtain ⟨evidence, rfl⟩ := (checkSystem_exact _ _ _ _).mp resultAt
    exact .checked ((infer_iff _ _ _ _).mp formedAt)
      (fun i => (MixedNat.run_iff _ _ _ _ _).mp (allTable_get selectedAt i)) evidence
  · intro derived
    cases derived with
    | @checked formed checkedRows typeAt rowsAt evidence =>
      have selected := allTable_complete _ checkedRows (fun i =>
        (MixedNat.run_iff host recognizer (scope := rowScope scope (guards i))
          (decls := decls.faceExtension (WrittenFace.ofScoped scope (guards i)).interpret.face)
          (rows i) (.check ⟨⟨_, rowForm formed.expected.form scope (guards i)⟩, none⟩) (checkedRows i)).mpr (rowsAt i))
      simp only [system, (infer_iff _ _ _ _).mpr typeAt, selected, Option.bind_eq_bind, Option.bind_some]
      exact (checkSystem_exact _ _ _ _).mpr ⟨evidence, rfl⟩

/-- Restricting the assembled system to a written face is an actual native mixed cut.
Its complete inferred member agrees with the independently checked mixed row. -/
theorem system_branch {formed : TypeReading c}
    {selected : ∀ i, SurfaceAt (rowScope scope (guards i)) (rowForm formed.expected.form scope (guards i))}
    (evidence : SystemEvidence formed.expected.form guards selected) (i : Fin width) :
    let table := MixedNat.systemTable formed.expected.form guards selected evidence
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization
      (NativeSystemProofTables.restricted table i) (NativeSystemProofTables.branchProof table i) :=
  NativeSystemProofTables.full_branch _ i

end System

end
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.MixedRussell
