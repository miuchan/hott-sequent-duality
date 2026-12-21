import CubicalLexicalDirectFullWallAscribedSynchronization
import CubicalLexicalAtomicConeConfluence

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.GuardedKanProfile

open SimpleFunctions (ReductionPath)

variable {host : Host} (profile : GuardedKanProfile host) (least : AscriptionGoalTests host)
variable {context : Presheaf.{0}} {scope : Telescope context n} {decls : VariableDeclarations scope}

/-- Keep every admitted full wall and contract directly to its
canonical checked residual. Several spellings of a row may witness the same step. -/
def canonicalMoves : {c : Presheaf.{0}} → {k : Nat} → {s : Telescope c k} → {ds : VariableDeclarations s} →
    CutSource s ds → CutSource s ds → Prop
  | _, _, s, _, .compose family cap guards walls, target =>
    ∃ (head : CheckedKanHead host family cap guards walls) (index : Fin _) (codes : KanAnnotations s),
      (profile.decideWall (guards index)).isSome = true ∧ codes ∈ profile.candidates s family guards index ∧
      ∃ cert : KanRootCertificate head index codes, target = (cert.canonicalize least).target
  | _, _, _, _, _, _ => False

def canonicalRoot : RootRelation := ⟨profile.canonicalMoves least⟩

def canonicalRules : RootRelation :=
  ⟨fun first next => profile.canonicalMoves least first next ∨ (canonicalTypeAliasRules host).moves first next⟩

def guardedWithAliases : RootRelation :=
  ⟨fun first next => profile.moves first next ∨ (canonicalTypeAliasRules host).moves first next⟩

private def rowsAt {arity : Nat} {family : Expr .formation n (scope.dimensionCount + 1)}
    {cap : CutSource scope decls} {guards : Fin arity → WrittenFace scope} {walls : ∀ i, WallSource (decls := decls) guards i}
    (head : CheckedKanHead host family cap guards walls) (index : Fin arity) :
    List {target // profile.canonicalMoves least (.compose family cap guards walls) target} :=
  match (profile.decideWall (guards index)).attach with
  | none => []
  | some decides =>
    (profile.candidates scope family guards index).attach.filterMap fun choice =>
      (checkKanByGuard profile.tests head index choice.val decides.val).map fun cert =>
        ⟨(cert.canonicalize least).target,
          ⟨head, index, choice.val, Option.isSome_iff_exists.mpr ⟨decides.val, decides.property⟩, choice.property, cert, rfl⟩⟩

private def canonicalRows : (first : CutSource scope decls) → List {target // profile.canonicalMoves least first target}
  | .compose family cap guards walls =>
    (checkKanHead host family cap guards walls).toList.flatMap fun head =>
      (List.finRange _).flatMap (profile.rowsAt least head)
  | _ => []

private theorem canonicalRows_complete {first next : CutSource scope decls}
    (move : profile.canonicalMoves least first next) :
    ∃ row ∈ profile.canonicalRows least first, row.val = next := by
  cases first <;> try exact move.elim
  case compose family guards cap walls =>
    obtain ⟨head, index, codes, supported, listed, cert, rfl⟩ := move
    obtain ⟨decides, computed⟩ := Option.isSome_iff_exists.mp supported
    refine ⟨⟨_, ⟨head, index, codes, supported, listed, cert, rfl⟩⟩, ?_, rfl⟩
    apply List.mem_flatMap.mpr
    refine ⟨head, Option.mem_toList.mpr (checkKanHead_complete head), List.mem_flatMap.mpr ⟨index, List.mem_finRange _, ?_⟩⟩
    simp only [rowsAt, Option.attach_eq_some _ ⟨decides, computed⟩]
    apply List.mem_filterMap.mpr
    refine ⟨⟨codes, listed⟩, List.mem_attach _ _, ?_⟩
    rw [checkKanByGuard_complete profile.tests decides cert]
    rfl

def canonicalWallEnumerator : FiniteRootEnumerator (profile.canonicalRoot least) :=
  ⟨profile.canonicalRows least, profile.canonicalRows_complete least⟩

/-- List the actual canonical targets of all guard rows, and the
least-type administrative alternatives, before iterating in context. -/
def canonicalEnumerator : FiniteRootEnumerator (profile.canonicalRules least) :=
  (profile.canonicalWallEnumerator least).union
    (FiniteRootEnumerator.ofUnique (canonicalTypeAliasSelector least) CanonicalTypeAliasRoot.targets_equal)

theorem canonicalRoot_principal {first next : CutSource scope decls}
    (move : profile.canonicalMoves least first next) : PrincipalRoot host first next := by
  cases first <;> try exact move.elim
  case compose =>
    obtain ⟨_, _, _, _, _, cert, rfl⟩ := move
    exact (cert.canonicalize least).principal

theorem canonicalRules_sound : RootSound (profile.canonicalRules least) host := by
  intro _ _ _ _ _ _ move
  exact move.elim (fun step => (profile.canonicalRoot_principal least step).toEquality) (canonicalTypeAlias_sound host)

theorem canonicalRules_strongNormalization :
    WellFounded (fun next first : CutSource scope decls => ContextStep (profile.canonicalRules least) first next) := by
  let rank := fun term : CutSource scope decls => (term.reductionWeight, ascriptionCost writtenFormationRank term)
  refine Subrelation.wf ?_ (InvImage.wf rank (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)
  intro next first move
  rcases ContextStep.splitRootUnion (left := profile.canonicalRoot least) (right := canonicalTypeAliasRules host) move with head | alias
  · exact Prod.Lex.left _ _ (head.decreases (fun root => principalRules_decrease host (profile.canonicalRoot_principal least root)))
  · have smaller := (alias.weakenRoots (nextRule := ascriptionAliasRules host writtenFormationRank)
      CanonicalTypeAliasRoot.as_alias).ascriptionAlias_descends
    change Prod.Lex Nat.lt Nat.lt (rank next) (rank first)
    have weight := (preorderWord_length next).symm.trans ((congrArg List.length smaller.1).trans (preorderWord_length first))
    exact Prod.lex_def.mpr (.inr ⟨weight, smaller.2⟩)

def canonicalNormalize (first : CutSource scope decls) : FinishedReduction (profile.canonicalRules least) first :=
  (profile.canonicalRules_strongNormalization least).fix
    (C := fun term => FinishedReduction (profile.canonicalRules least) term)
    (fun term descend =>
      match presence : (profile.canonicalEnumerator least).children term with
      | [] => ⟨term, .refl term, ((profile.canonicalEnumerator least).empty_children_iff term).mp (by rw [presence]; rfl)⟩
      | child :: _ =>
        let rest := descend child.val child.property
        ⟨rest.normal, .more child.property rest.path, rest.terminal⟩) first

theorem canonicalNormalize_observe (first : CutSource scope decls) :
    observe host (profile.canonicalNormalize least first).normal = observe host first :=
  (((profile.canonicalNormalize least first).path).toEquality (profile.canonicalRules_sound least)).observe_eq.symm

private theorem aliases_convert {total : RootRelation} {first next : CutSource scope decls}
    (embed : ∀ {c k} {s : Telescope c k} {ds : VariableDeclarations s} {a b : CutSource s ds},
      (canonicalTypeAliasRules host).moves a b → total.moves a b)
    (path : ContextSteps (canonicalTypeAliasRules host) first next) : SourceConversion total first next :=
  path.lift id (fun move => .single (.inl (move.weakenRoots embed)))

private theorem canonical_expands {first next : CutSource scope decls}
    (move : (profile.canonicalRules least).moves first next) : SourceConversion profile.guardedWithAliases first next := by
  rcases move with canonical | alias
  · cases first <;> try exact canonical.elim
    case compose family guards cap walls =>
      obtain ⟨head, index, codes, supported, listed, cert, rfl⟩ := canonical
      have earlier : SourceConversion profile.guardedWithAliases (.compose family cap guards walls) cert.target :=
        .single (.inl (.root (.inl ⟨head, index, codes, supported, listed, cert, rfl⟩)))
      exact earlier.trans (aliases_convert Or.inr (cert.reachesCanonical least))
  · exact .single (.inl (.root (.inr alias)))

private theorem guarded_recovers {first next : CutSource scope decls}
    (move : profile.guardedWithAliases.moves first next) : SourceConversion (profile.canonicalRules least) first next := by
  rcases move with earlier | alias
  · cases first <;> try exact earlier.elim
    case compose family guards cap walls =>
      obtain ⟨head, index, codes, supported, listed, cert, rfl⟩ := earlier
      have canonical : SourceConversion (profile.canonicalRules least)
          (.compose family cap guards walls) (cert.canonicalize least).target :=
        .single (.inl (.root (.inl ⟨head, index, codes, supported, listed, cert, rfl⟩)))
      exact canonical.trans (aliases_convert Or.inr (cert.reachesCanonical least)).reverse
  · exact .single (.inl (.root (.inr alias)))

/-- Replacing the guarded wall moves by their actual canonical
shortcuts preserves literal conversion under all compatible contexts. -/
theorem canonicalConversion_iff (first next : CutSource scope decls) :
    SourceConversion (profile.canonicalRules least) first next ↔ SourceConversion profile.guardedWithAliases first next :=
  ⟨fun path => path.convert_via_roots (profile.canonical_expands least),
    fun path => path.convert_via_roots (profile.guarded_recovers least)⟩

/-- The conversion comparison still holds in the presence of any
additional unchanged root rules. The checked replay is entirely local. -/
theorem canonicalConversion_iff_with (other : RootRelation) (first next : CutSource scope decls) :
    SourceConversion ⟨fun a b => (profile.canonicalRules least).moves a b ∨ other.moves a b⟩ first next ↔
      SourceConversion ⟨fun a b => profile.guardedWithAliases.moves a b ∨ other.moves a b⟩ first next := by
  constructor
  · intro path
    apply path.convert_via_roots
    intro _ _ _ _ _ _ move
    rcases move with canonical | retained
    · exact (profile.canonical_expands least canonical).map id (fun step => step.weakenRoots Or.inl)
    · exact .single (.inl (.root (.inr retained)))
  · intro path
    apply path.convert_via_roots
    intro _ _ _ _ _ _ move
    rcases move with guarded | retained
    · exact (profile.guarded_recovers least guarded).map id (fun step => step.weakenRoots Or.inl)
    · exact .single (.inl (.root (.inr retained)))

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.GuardedKanProfile
