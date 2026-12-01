import CubicalLexicalDirectCheckedAdministrativeTransport

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionPath)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

/-- The least registered name of the actual reading. An unregistered
name has no alias step and keeps its written label. -/
noncomputable def canonicalName (host : Host) (decls : VariableDeclarations scope) (label : Nat) : Nat :=
  match checked : eliminate host (.name (decls := decls) label) with
  | none => label
  | some reading =>
    Classical.choose (checkedNameAlias_reaches_terminal (eliminate_reflects host _ reading checked))

private theorem canonicalName_spec {label : Nat} {reading : SurfaceReading scope}
    (accepted : Derives host (decls := decls) (.name label) reading) :
    (∃ result, Derives host (decls := decls) (.name (canonicalName host decls label)) result ∧
      result.inferredMember = reading.inferredMember) ∧
    ∀ other, (∃ result, Derives host (decls := decls) (.name other) result ∧
      result.inferredMember = reading.inferredMember) → canonicalName host decls label ≤ other := by
  unfold canonicalName
  split
  · rename_i denied
    rw [accepted.accepts] at denied
    contradiction
  · rename_i result offered
    have equality := Option.some.inj (offered.symm.trans accepted.accepts)
    subst result
    exact (Classical.choose_spec (checkedNameAlias_reaches_terminal (eliminate_reflects host _ reading offered))).2.2

private theorem canonicalName_same {left right : Nat} {initial selected : SurfaceReading scope}
    (firstAt : Derives host (decls := decls) (.name left) initial)
    (nextAt : Derives host (decls := decls) (.name right) selected)
    (same : initial.inferredMember = selected.inferredMember) :
    canonicalName host decls left = canonicalName host decls right := by
  obtain ⟨⟨_, leastLeft, readsLeft⟩, leftBelow⟩ := canonicalName_spec firstAt
  obtain ⟨⟨_, leastRight, readsRight⟩, rightBelow⟩ := canonicalName_spec nextAt
  exact Nat.le_antisymm (leftBelow _ ⟨_, leastRight, readsRight.trans same.symm⟩)
    (rightBelow _ ⟨_, leastLeft, readsLeft.trans same⟩)

private theorem canonicalName_reaches (host : Host) (decls : VariableDeclarations scope) (label : Nat) :
    ContextSteps (checkedNameAliasRules host) (.name (decls := decls) label) (.name (canonicalName host decls label)) := by
  cases checked : eliminate host (.name (decls := decls) label) with
  | none =>
    have same : canonicalName host decls label = label := by
      unfold canonicalName
      split
      · rfl
      · rename_i offered read
        rw [checked] at read
        contradiction
    rw [same]
    exact .refl _
  | some reading =>
    let accepted := eliminate_reflects host (.name (decls := decls) label) reading checked
    obtain ⟨⟨_, chosen, agrees⟩, minimal⟩ := canonicalName_spec accepted
    rcases Nat.lt_or_eq_of_le (minimal label ⟨reading, accepted, rfl⟩) with less | same
    · exact .single (.root (.alias less accepted chosen agrees.symm))
    · rw [same]
      exact .refl _

/-- Normalize primitive names within their own telescopes, leaving
all annotations, substitution scripts, and typed frame indices intact. -/
noncomputable def normalizeNames (host : Host) :
    {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} → {ds : VariableDeclarations s} →
    CutSource s ds → CutSource s ds
  | _, _, _, _, .ascribe written term => .ascribe written term
  | _, _, _, _, .ascribeCode written term => .ascribeCode written term
  | _, _, _, _, .ascribeBuilt written child => .ascribeBuilt written (normalizeNames host child)
  | _, _, _, _, .ascribeBuiltCode written child => .ascribeBuiltCode written (normalizeNames host child)
  | _, _, _, ds, .name label => .name (canonicalName host ds label)
  | _, _, _, _, .variable index => .variable index
  | _, _, _, _, .cut ctx child => .cut ctx (normalizeNames host child)
  | _, _, _, _, .lambda head child => .lambda head (normalizeNames host child)
  | _, _, _, _, .apply left right => .apply (normalizeNames host left) (normalizeNames host right)
  | _, _, _, _, .pair head tail left right => .pair head tail (normalizeNames host left) (normalizeNames host right)
  | _, _, _, _, .first child => .first (normalizeNames host child)
  | _, _, _, _, .second child => .second (normalizeNames host child)
  | _, _, _, _, .pathAbstract child => .pathAbstract (normalizeNames host child)
  | _, _, _, _, .pathAt family lower upper body =>
    .pathAt family (normalizeNames host lower) (normalizeNames host upper) (normalizeNames host body)
  | _, _, _, _, .pathApply child position => .pathApply (normalizeNames host child) position
  | _, _, _, _, .glue formed base part => .glue formed (normalizeNames host base) (normalizeNames host part)
  | _, _, _, _, .unglue child => .unglue (normalizeNames host child)
  | _, _, _, _, .compose family cap guards walls =>
    .compose family (normalizeNames host cap) guards (fun i => normalizeNames host (walls i))

theorem normalizeNames_reaches (host : Host) (written : CutSource scope decls) :
    ContextSteps (checkedNameAliasRules host) written (normalizeNames host written) := by
  induction written with
  | name label => exact canonicalName_reaches host _ label
  | ascribe => exact .refl _
  | ascribeCode => exact .refl _
  | «variable» => exact .refl _
  | ascribeBuilt code _ ih => exact ih.lift (CutSource.ascribeBuilt code) (fun step => .single (.ascribeBuilt code step))
  | ascribeBuiltCode code _ ih =>
    exact ih.lift (CutSource.ascribeBuiltCode code) (fun step => .single (.ascribeBuiltCode code step))
  | cut ctx _ ih => exact ih.lift (CutSource.cut ctx) (fun step => .single (.cut ctx step))
  | lambda head _ ih => exact ih.lift (CutSource.lambda head) (fun step => .single (.lambda head step))
  | first _ ih => exact ih.lift CutSource.first (fun step => .single (.first step))
  | second _ ih => exact ih.lift CutSource.second (fun step => .single (.second step))
  | pathAbstract _ ih => exact ih.lift CutSource.pathAbstract (fun step => .single (.pathAbstract step))
  | pathApply _ position ih =>
    exact ih.lift (fun child => CutSource.pathApply child position) (fun step => .single (.pathApply position step))
  | unglue _ ih => exact ih.lift CutSource.unglue (fun step => .single (.unglue step))
  | apply left right leftPath rightPath =>
    exact (leftPath.lift (fun child => CutSource.apply child right) (fun step => .single (.applyFn right step))).trans
      (rightPath.lift (CutSource.apply (normalizeNames host left)) (fun step => .single (.applyArg _ step)))
  | pair head tail left right leftPath rightPath =>
    exact (leftPath.lift (fun child => CutSource.pair head tail child right)
      (fun step => .single (.pairLeft head tail right step))).trans
      (rightPath.lift (CutSource.pair head tail (normalizeNames host left))
        (fun step => .single (.pairRight head tail _ step)))
  | glue formed base part basePath partPath =>
    exact (basePath.lift (fun child => CutSource.glue formed child part)
      (fun step => .single (.glueBase formed part step))).trans
      (partPath.lift (CutSource.glue formed (normalizeNames host base))
        (fun step => .single (.gluePart formed _ step)))
  | pathAt family lower upper body low high middle =>
    have goLow := low.lift (fun child => CutSource.pathAt family child upper body)
      (fun step => .single (ContextStep.pathLower family upper body step))
    have goHigh := high.lift (fun child => CutSource.pathAt family (normalizeNames host lower) child body)
      (fun step => .single (ContextStep.pathUpper family _ body step))
    have goBody := middle.lift (CutSource.pathAt family (normalizeNames host lower) (normalizeNames host upper))
      (fun step => .single (ContextStep.pathBody family _ _ step))
    exact (goLow.trans goHigh).trans goBody
  | compose family cap guards walls capPath wallPaths =>
    exact (capPath.lift (fun child => CutSource.compose family child guards walls)
      (fun step => .single (.composeCap family guards walls step))).trans
      (ContextSteps.compose_walls guards walls family _ _ wallPaths)

theorem ContextStep.normalizeNames_eq {first next : CutSource scope decls}
    (move : ContextStep (checkedNameAliasRules host) first next) :
    normalizeNames host first = normalizeNames host next := by
  induction move with
  | root actual =>
    cases actual with
    | alias _ firstAt nextAt same =>
      exact congrArg CutSource.name (canonicalName_same firstAt nextAt same)
  | @composeWall _ _ _ _ _ family cap guards before after index _ others ih =>
    have equalRows : (fun i => normalizeNames host (before i)) = fun i => normalizeNames host (after i) := by
      funext i
      by_cases picked : i = index
      · subst i
        exact ih
      · rw [others i picked]
    exact congrArg (CutSource.compose family (normalizeNames host cap) guards) equalRows
  | _ => simp_all only [normalizeNames] <;> rfl

theorem ContextSteps.normalizeNames_eq {first next : CutSource scope decls}
    (moves : ContextSteps (checkedNameAliasRules host) first next) :
    normalizeNames host first = normalizeNames host next := by
  induction moves with
  | refl => rfl
  | more move _ ih => exact move.normalizeNames_eq.trans ih

theorem normalizeNames_idempotent (host : Host) (written : CutSource scope decls) :
    normalizeNames host (normalizeNames host written) = normalizeNames host written :=
  (ContextSteps.normalizeNames_eq (normalizeNames_reaches host written)).symm

theorem normalizeNames_weight (host : Host) (written : CutSource scope decls) :
    (normalizeNames host written).reductionWeight = written.reductionWeight := by
  induction written with
  | compose family cap guards walls capWeight wallWeights =>
    simp only [normalizeNames, reductionWeight, capWeight, funext wallWeights]
  | _ => simp_all only [normalizeNames, reductionWeight]

theorem ScriptEquivalent.normalizeNames {first next : CutSource scope decls}
    (same : ScriptEquivalent first next) : ScriptEquivalent (normalizeNames host first) (normalizeNames host next) := by
  induction same with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | ascribeBuilt code _ ih => exact .ascribeBuilt code ih
  | ascribeBuiltCode code _ ih => exact .ascribeBuiltCode code ih
  | cut ctx written geometry sound _ ih => exact .cut ctx written geometry sound ih
  | lambda head _ ih => exact .lambda head ih
  | apply _ _ left right => exact .apply left right
  | pair head tail _ _ left right => exact .pair head tail left right
  | first _ ih => exact .first ih
  | second _ ih => exact .second ih
  | pathAbstract _ ih => exact .pathAbstract ih
  | pathAt family _ _ _ left right middle => exact .pathAt family left right middle
  | pathApply position _ ih => exact .pathApply position ih
  | glue formed _ _ base part => exact .glue formed base part
  | unglue _ ih => exact .unglue ih
  | compose family guards _ _ cap walls => exact .compose family guards cap walls

noncomputable def normalizeNameClass (host : Host) : ScriptClass scope decls → ScriptClass scope decls :=
  Quotient.lift (fun written => scriptClass (normalizeNames host written))
    (fun _ _ same => Quotient.sound (same.normalizeNames (host := host)))

theorem QuotientScriptStep.normalizeNameClass_eq {first next : ScriptClass scope decls}
    (move : QuotientScriptStep (checkedNameAliasRules host) first next) :
    normalizeNameClass host first = normalizeNameClass host next := by
  obtain ⟨_, _, literal, rfl, rfl⟩ := move
  exact congrArg scriptClass literal.normalizeNames_eq

/-- Two written terms have the same canonical name class exactly
when actual checked alias steps relate their script representatives. -/
theorem normalizeNames_reflects_aliasConversion (host : Host) (first next : CutSource scope decls) :
    scriptClass (normalizeNames host first) = scriptClass (normalizeNames host next) ↔
      ScriptClassConversion (checkedNameAliasRules host) (scriptClass first) (scriptClass next) := by
  constructor
  · intro same
    apply (scriptConversion_iff_join_of_confluence (checkedNameAliasRules_confluent host) _ _).mpr
    exact (show ScriptJoin (checkedNameAliasRules host) first next from
      ⟨_, _, normalizeNames_reaches host first, normalizeNames_reaches host next,
        Quotient.exact (s := scriptSetoid scope decls) same⟩).quotient
  · intro converts
    have preserved {a b : ScriptClass scope decls}
        (path : ScriptClassConversion (checkedNameAliasRules host) a b) :
        normalizeNameClass host a = normalizeNameClass host b := by
      induction path with
      | refl => rfl
      | more edge _ tail =>
        exact (edge.elim QuotientScriptStep.normalizeNameClass_eq
          (fun other => other.normalizeNameClass_eq.symm)).trans tail
    exact preserved converts

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
