import CubicalSignatureResidualBasedBoundaries
import CubicalSignatureSymbolicClosures

namespace NatCubical.Glue.Sections.SignatureIntrinsicBoundaries

open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ProfileCompiler
open LedgerIteration
open DeclarativeRaw.Named (Names)
open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (Value)
open SignatureCompleteSignature (Locals fullHost)
open SignatureLexicalBoundaryLowering (HeadNames)
open SignatureSymbolicClosures (Openings Bindings withClosures withClosures_sound)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Root Label : Type m}
  {table : Table SortLabel VarLabel Token Root Label} {sorts : Names SortLabel J.Obj}
  {header : Table.Checked sorts table} {scope : DemandScope.{m,m,m} J}
  {names : Names VarLabel scope.Variable} {registry : HeadResolution.Registry header.interleaved}

def Extension.union (base added : Extension header names registry) : Extension header names registry :=
  fun locals source {_ _} term => base locals source term ∨ added locals source term

/-- Adding a scoped symbolic rule does not change the typed code or
    syntax of a derivation that used the original rules. -/
theorem Compiles.mapExtension {heads : HeadNames header registry}
    {base added : Extension header names registry}
    (includes : ∀ {locals source i d} {term : Symbolic header names i d},
      base locals source term → added locals source term)
    {locals : List (Option (Local header names))} {source : SignatureCompleteTerms.Raw registry} {i d}
    {term : Symbolic header names i d} (checked : Compiles header names registry heads base locals source term) :
    Compiles header names registry heads added locals source term := by
  induction checked with
  | localVar found => exact .localVar found
  | letE _ _ value body => exact .letE value body
  | letUnrepresented _ body => exact .letUnrepresented body
  | finiteCall selected found numbering terms _ arguments => exact .finiteCall selected found numbering terms arguments
  | call selected found terms _ arguments => exact .call selected found terms arguments
  | refl _ body => exact .refl body
  | extension support read => exact .extension support (includes read)

section Semantics

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains header.signature} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (header.signature.profile C) Y}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows)
  (external : SignatureExternalProducts.Host.{u}) (full : FullTarget rows (domains.templates C))
  (supplier : SignatureCompleteTerms.Supplier registry environment Value)
  (Γ : Context.{u}) (valuation : scope.Env Y)

abbrev ExtensionSound (extra : Extension header names registry) : Prop :=
  ∀ {symbolic lexical source i d} {term : Symbolic header names i d} {result},
    extra symbolic source term →
    Related header names environment Γ valuation symbolic lexical →
    (fullHost registry environment external full supplier).term Γ lexical source = some result →
    Realizes header names environment Γ valuation term result

variable {environment external full supplier Γ valuation}

theorem Compatible.union {base added : Extension header names registry}
    (laws : Compatible header names registry base environment external full supplier Γ valuation)
    (sound : ExtensionSound environment external full supplier Γ valuation added) :
    Compatible header names registry (base.union added) environment external full supplier Γ valuation where
  constructorResult := laws.constructorResult
  reflexivity := laws.reflexivity
  finite := laws.finite
  extension := by
    intro _ _ _ _ _ _ _ derivation related checked
    exact derivation.elim (fun old => laws.extension old related checked) (fun fresh => sound fresh related checked)

/-- A closure opening can supply additional symbolic rules in that
    same model when its actual stack relates the original lexical locals. -/
theorem Compatible.withClosures {heads : HeadNames header registry}
    {base : Extension header names registry} (openings : Openings header names)
    (laws : Compatible header names registry base environment external full supplier Γ valuation)
    (captures : ∀ {symbolic : List (Option (Local header names))} {lexical : Locals Γ},
      Related header names environment Γ valuation symbolic lexical →
      ∀ entries, openings symbolic = some entries →
        Bindings header names environment external Γ valuation entries lexical) :
    Compatible header names registry (withClosures header names registry heads base openings)
      environment external full supplier Γ valuation where
  constructorResult := laws.constructorResult
  reflexivity := laws.reflexivity
  finite := laws.finite
  extension := by
    intro _ _ _ _ _ _ _ derived related checked
    exact withClosures_sound header names registry heads base openings environment external full supplier Γ valuation
      laws related (captures related) derived checked

end Semantics
end
end NatCubical.Glue.Sections.SignatureIntrinsicBoundaries

namespace NatCubical.Glue.Sections.SignatureResidualBasedBoundaries

open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ProfileCompiler
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
open LedgerIteration
open DeclarativeRaw.Named (Names)
open SignatureIntrinsicBoundaries (Extension Local Symbolic Compiles Compatible Related ExtensionSound Realizes)
open SignatureLexicalBoundaryLowering (HeadNames)
open SignatureSymbolicClosures (Closure Dispatches Openings Bindings visible withClosures)
open SignatureGeneratedComputations (Site Placement)
open SignatureNestedInfinitary (Resolved NodeCertificate)
open InfinitaryOperands (Slot)
open SignatureCompleteSignature (Locals fullHost)
open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (Value)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {body : Independent.Body (J := J) table}
  (accepted : AdaptiveSequential.Compiled C sorts sortEq body)
  {registry : HeadResolution.Registry accepted.headers.interleaved}
  {Index : Type m} {sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry}
  (placement : Placement sites accepted.headers)
  {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable}
  (heads : HeadNames accepted.headers registry) (base : Extension accepted.headers names registry)

abbrev combinedBase : Extension accepted.headers names registry :=
  base.union (Generated accepted placement)

variable (openings : Openings accepted.headers names)

abbrev combinedRules : Extension accepted.headers names registry :=
  withClosures accepted.headers names registry heads (combinedBase accepted placement base) openings

variable {entries : List (Option (Closure accepted.headers names))}

/-- A positive application may consume a generated J or beta proof
    as its actual symbolic operand. The function can still be a closure. -/
inductive GeneratedApplication (entries : List (Option (Closure accepted.headers names))) :
    SignatureCompleteTerms.Raw registry → {i : J.Obj} → {d : Nat} → Symbolic accepted.headers names i d → Prop where
  | positive {function argument i d k e} {operand : Symbolic accepted.headers names i d}
      {result : Symbolic accepted.headers names k e} {fn next : Closure accepted.headers names}
      (functionRead : Dispatches accepted.headers names registry heads
        (combinedBase accepted placement base) entries function fn)
      (generated : Generated accepted placement (visible accepted.headers names entries) argument operand)
      (step : fn.Positive ⟨i, d, operand⟩ next)
      (readback : next.readback = some ⟨k, e, result⟩) :
      GeneratedApplication entries (.positiveApply function argument) result

variable (opened : openings (visible accepted.headers names entries) = some entries)

include opened in
theorem GeneratedApplication.compiles {source : SignatureCompleteTerms.Raw registry} {i d}
    {result : Symbolic accepted.headers names i d}
    (application : GeneratedApplication accepted placement heads base entries source result) :
    Compiles accepted.headers names registry heads (combinedRules accepted placement heads base openings)
      (visible accepted.headers names entries) source result := by
  cases application with
  | positive functionRead generated step readback =>
    have ordinary := (Generated.compiles accepted placement heads generated).mapExtension
      (added := combinedBase accepted placement base) (fun read => Or.inr read)
    have dispatch := Dispatches.positiveApply functionRead (.ordinary ordinary) rfl step
    exact dispatch.compiles opened rfl readback trivial

section Constructor

variable {head : Nat} {labels : List Nat}
  {operands : ∀ selected : Resolved registry head labels, Slot selected.val → SignatureCompleteTerms.Raw registry}
  (selected : Resolved registry head labels)
  (terms : ∀ slot : Slot selected.val,
    Symbolic accepted.headers names ((accepted.headers.signature.head selected.val).inputs.scope.sort slot)
      ((accepted.headers.signature.head selected.val).inputs.scope.cube slot))
  (focus : Slot selected.val)
  (mixed : GeneratedApplication accepted placement heads base entries (operands selected focus) (terms focus))
  (others : ∀ slot, slot ≠ focus →
    Compiles accepted.headers names registry heads (combinedRules accepted placement heads base openings)
      (visible accepted.headers names entries) (operands selected slot) (terms slot))

include opened mixed others in
private theorem call_children (slot : Slot selected.val) :
    Compiles accepted.headers names registry heads (combinedRules accepted placement heads base openings)
      (visible accepted.headers names entries) (operands selected slot) (terms slot) := by
  classical
  by_cases same : slot = focus
  · subst slot
    exact mixed.compiles accepted placement heads base openings opened
  · exact others slot same

include opened mixed others in
/-- The original constructor node, generated elimination or beta
    operand, and closure application all share one intrinsic derivation. -/
theorem mixed_call_compiles (found : registry.check head labels = some selected) :
    Compiles accepted.headers names registry heads (combinedRules accepted placement heads base openings)
      (visible accepted.headers names entries) (.call head labels operands) (Symbolic.call heads selected terms) :=
  .call selected found terms (call_children accepted placement heads base openings opened selected terms focus mixed others)

variable {domains : Signature.Domains accepted.headers.signature} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (accepted.headers.signature.profile C) Y}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows)
  (external : SignatureExternalProducts.Host.{u}) (full : FullTarget rows (domains.templates C))
  (supplier : SignatureCompleteTerms.Supplier registry environment Value)
  (Γ : Context.{u}) (valuation : scope.Env Y)

/-- Replay the mixed derivation against the original recursive
    checker and the actual model valuation. -/
theorem mixed_call_interprets (found : registry.check head labels = some selected)
    (opened : openings (visible accepted.headers names entries) = some entries)
    (focus : Slot selected.val)
    (mixed : GeneratedApplication accepted placement heads base entries (operands selected focus) (terms focus))
    (others : ∀ slot, slot ≠ focus →
      Compiles accepted.headers names registry heads (combinedRules accepted placement heads base openings)
        (visible accepted.headers names entries) (operands selected slot) (terms slot))
    (laws : Compatible accepted.headers names registry base environment external full supplier Γ valuation)
    (generatedSound : ExtensionSound (names := names) environment external full supplier Γ valuation (Generated accepted placement))
    (captures : ∀ {symbolic : List (Option (Local accepted.headers names))} {lexical : Locals Γ},
      Related accepted.headers names environment Γ valuation symbolic lexical →
      ∀ selectedEntries, openings symbolic = some selectedEntries →
        Bindings accepted.headers names environment external Γ valuation selectedEntries lexical)
    {lexical : Locals Γ} {result : Value Γ}
    (related : Related accepted.headers names environment Γ valuation (visible accepted.headers names entries) lexical)
    (checked : (fullHost registry environment external full supplier).term Γ lexical (.call head labels operands) = some result) :
    let attempts := fun slot => ((fullHost registry environment external full supplier).term
      Γ lexical (operands selected slot)).bind Value.eraseCore
    Realizes accepted.headers names environment Γ valuation (Symbolic.call heads selected terms) result ∧
      ∃ cert : NodeCertificate environment attempts,
        supplier.node Γ lexical head labels selected (operands selected) attempts = some cert ∧
        result = .core (cert.result full) ∧
        DemandTerm.Eval rows valuation ((Symbolic.call heads selected terms).code.lower C) (rows.output (cert.row full).val) := by
  have sound : Compatible accepted.headers names registry (combinedRules accepted placement heads base openings)
      environment external full supplier Γ valuation :=
    Compatible.withClosures (heads := heads) openings (laws.union generatedSound) captures
  have realized := (mixed_call_compiles accepted placement heads base openings opened selected terms focus mixed others found).interprets
    sound related checked
  refine ⟨realized, ?_⟩
  change SignatureCompleteTerms.elaborate _ _ _ _ _ _ _ _ (.call head labels operands) = _ at checked
  rw [SignatureCompleteTerms.elaborate_call, found] at checked
  obtain ⟨cert, supplied, rfl⟩ := Option.map_eq_some_iff.mp checked
  refine ⟨cert, supplied, rfl, ?_⟩
  obtain ⟨cube, evaluates, core, erased, denotes⟩ := realized
  cases Option.some.inj erased
  have native := ((environment.host Γ).read_exact _ _).mpr denotes
  have atRow := ((environment.host Γ).read_exact _ _).mpr (laws.constructorResult selected.val (cert.row full).val)
  exact Option.some.inj (native.symm.trans atRow) ▸ evaluates

end Constructor
end
end NatCubical.Glue.Sections.SignatureResidualBasedBoundaries
