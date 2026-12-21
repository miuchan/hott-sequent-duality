import CubicalNativeResidualReceiptDiscovery

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.OrdinaryReceiptHints

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open GeneratedFormation (Names Resolver Certificate)
open NativeCutProof (ordinaryPackedRoots)
open NativeCutProof.NatNormalization
open NativeCutProof.NatNormalization.PartialPrincipalSearch (markedRoots)
open NativeJudgement (CompatibleStep)
open CertifiedResidualReplay (PrefixReceipt)
open ResidualReceiptDiscovery (Hints ready find find_complete)
open AutomaticOrdinaryCuts (Receipt readReceipt)

variable {names : Names} (resolve : Resolver names)
  {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}

private theorem exact {first next : NativeCutProof scope} (beta : NativeCutProof.OrdinaryBeta first next) :
    Integrated.Exact first next :=
  Integrated.includes_sigma_trace ((ordinaryPackedRoots.compatible beta beta.preserves_inferredMember).weakenRoots
    (larger := RebuiltSigmaProjection.traceRoots) Or.inr)

/-- The actual ordinary β result gives the residual scheduler a positive
    exact prefix at the current native proof, retaining its original member. -/
def ofReceipt {proof : NativeJudgement true scope a} (receipt : Receipt (pack proof)) : PrefixReceipt proof :=
  PrefixReceipt.ofPacked (.single (exact receipt.beta)) (fun same => by
    have shorter := receipt.beta.treeSize_lt
    rw [← same] at shorter
    exact (Nat.lt_irrefl _) shorter)

/-- At each reachable proof premise, re-read the actual typed ordinary
    head using the registered formation descriptors. No proof-key table
    or list of hand-written positive replies is needed. -/
def hints : Hints := fun proof => (readReceipt resolve (pack proof)).map ofReceipt

theorem ready_iff (proof : NativeJudgement true scope a) :
    ready (hints resolve) proof ↔ (readReceipt resolve (pack proof)).isSome = true := by
  change ((readReceipt resolve (pack proof)).map ofReceipt).isSome = true ↔ _
  rw [Option.isSome_map]

section Sigma

variable {domain : Small c} {family : Small domain.family.total}
  {left : Section domain} {right : Section (family.reindex left.member)}
  (tail : Derivation domain.family.total family)
  (lhs : NativeJudgement false scope left) (rhs : NativeJudgement false scope right)

/-- Registered literal first projections automatically supply the exact
    residual receipt selected by the ordinary checker. -/
theorem first_ready (complete : resolve.Complete) (head : Derivation c domain)
    (domainNamed : Certificate names head) (familyNamed : Certificate names (.given family))
    (selected : lhs.formation = head) :
    ready (hints resolve) (.first head (.pair tail lhs.allowCuts rhs.allowCuts)) := by
  obtain ⟨receipt, found⟩ :=
    AutomaticOrdinaryCuts.first_receipt resolve complete head tail lhs rhs domainNamed familyNamed selected
  exact (ready_iff resolve _).mpr (Option.isSome_iff_exists.mpr ⟨receipt, found⟩)

/-- The second projection compares the literal dependent right formation
    selected by the actual first member. -/
theorem second_ready (complete : resolve.Complete) (domainNamed : Certificate names (.given domain)) (tailNamed : Certificate names tail)
    (fibreNamed : Certificate names (.pull tail left.member))
    (selected : rhs.formation = .pull tail left.member) :
    ready (hints resolve) (.second tail (.pair tail lhs.allowCuts rhs.allowCuts)) := by
  obtain ⟨receipt, found⟩ :=
    AutomaticOrdinaryCuts.second_receipt resolve complete tail lhs rhs domainNamed tailNamed fibreNamed selected
  exact (ready_iff resolve _).mpr (Option.isSome_iff_exists.mpr ⟨receipt, found⟩)

end Sigma

/-- Automatic ordinary receipts remain discoverable at every actual
    compatible native premise, including inside a dependent frame. -/
theorem available_in_frame {inner : NativeJudgement true scope a}
    {outer : Presheaf.{0}} {m : Nat} {s : Telescope outer m} {B : Small outer} {b : Section B}
    {whole : NativeJudgement true s b}
    (frame : PartialPrincipalSearch.Frame inner whole) (accepted : ready (hints resolve) inner) :
    (find (hints resolve) (pack whole)).isSome = true := by
  have marked : CompatibleStep (markedRoots (ready (hints resolve))) inner inner := .root ⟨accepted, rfl⟩
  have lifted := frame.carry marked
  rw [frame.original] at lifted
  exact find_complete (hints resolve) lifted

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.OrdinaryReceiptHints
