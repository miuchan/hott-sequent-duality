import CubicalNativeRecursiveSystemKanBeta

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open CheckedTermSystems (face intersection inclusion)
open NativeSystemProofTables (Table)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope} {host : Host}

abbrev proofCut {old new : Presheaf.{0}} {source : Telescope old n} (change : Map new old) :=
  MixedSubstitution.Code.factor source change

/-- Independent equality derivations of recursive checked terms.
The two system rules use the original branch and overlap contexts,
and the remaining rules may put those equations under typed terms. -/
inductive Equation (host : Host) : {c : Presheaf.{0}} → {n : Nat} →
    {scope : Telescope c n} → {decls : VariableDeclarations scope} → {left right : NativeCutProof scope} →
    Term host scope decls left → Term host scope decls right → Prop
  | refl {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {proof : NativeCutProof scope} (value : Term host scope decls proof) : Equation host value value
  | symm {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {left right : NativeCutProof scope} {a : Term host scope decls left} {b : Term host scope decls right} :
      Equation host a b → Equation host b a
  | trans {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {left middle right : NativeCutProof scope} {a : Term host scope decls left} {b : Term host scope decls middle}
      {d : Term host scope decls right} : Equation host a b → Equation host b d → Equation host a d
  | lexical {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {first next : CutSource scope decls} {a b : SurfaceReading scope}
      (left : Derives host first a) (right : Derives host next b) (conversion : ContextualEquality host first next) :
      Equation host (.written first a left) (.written next b right)
  | fullFace {c : Presheaf.{0}} {n width : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {type : Small c} {form : Derivation c type} {guards : Fin width → WrittenFace scope}
      (table : Table scope form guards)
      (rows : ∀ i, Term host (.face scope (face guards i)) (decls.faceExtension _)
        (NativeSystemProofTables.branchProof table i)) (i : Fin width) :
      Equation host
        (.cut (.face scope (face guards i)) (decls.faceExtension _)
          (proofCut (forgetFace (face guards i))) (.system table rows))
        (rows i)
  | systems {c : Presheaf.{0}} {n width otherWidth : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {type : Small c} {form : Derivation c type} {guards : Fin width → WrittenFace scope}
      {other : Fin otherWidth → WrittenFace scope} (left : Table scope form guards) (right : Table scope form other)
      (leftRows : ∀ i, Term host (.face scope (face guards i)) (decls.faceExtension _)
        (NativeSystemProofTables.branchProof left i))
      (rightRows : ∀ j, Term host (.face scope (face other j)) (decls.faceExtension _)
        (NativeSystemProofTables.branchProof right j))
      (compares : ∀ i j, Equation host
        (.cut (.face scope (intersection (face guards i) (face other j))) (decls.faceExtension _)
          (proofCut (inclusion (intersection (face guards i) (face other j)) (face guards i)
            fun active => active.1)) (leftRows i))
        (.cut (.face scope (intersection (face guards i) (face other j))) (decls.faceExtension _)
          (proofCut (inclusion (intersection (face guards i) (face other j)) (face other j)
            fun active => active.2)) (rightRows j))) :
      Equation host (.system left leftRows) (.system right rightRows)
  | cut {old new : Presheaf.{0}} {n k : Nat} {scope : Telescope old n} {decls : VariableDeclarations scope}
      (target : Telescope new k) (declarations : VariableDeclarations target) {change : Map new old}
      (written : MixedSubstitution.Code new scope change) {left right : NativeCutProof scope}
      {a : Term host scope decls left} {b : Term host scope decls right} (same : Equation host a b) :
      Equation host (.cut target declarations written a) (.cut target declarations written b)
  | cutIdentity {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {proof : NativeCutProof scope} (body : Term host scope decls proof)
      (written : MixedSubstitution.Code c scope (Map.identityMap c)) :
      Equation host (.cut scope decls written body) body
  | cutFusion {old middle new : Presheaf.{0}} {n k l : Nat}
      {scope : Telescope old n} {decls : VariableDeclarations scope}
      (mid : Telescope middle k) (midDecls : VariableDeclarations mid)
      (target : Telescope new l) (targetDecls : VariableDeclarations target)
      {earlier : Map middle old} {later : Map new middle}
      (first : MixedSubstitution.Code middle scope earlier) (next : MixedSubstitution.Code new mid later)
      {proof : NativeCutProof scope} (body : Term host scope decls proof) :
      Equation host (.cut target targetDecls next (.cut mid midDecls first body))
        (.cut target targetDecls (first.precompose later) body)
  | lambda {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {domain : Small c} (head : Derivation c domain) {type : Small domain.family.total} {a b : Section type}
      {left : NativeJudgement true (.term scope domain) a} {right : NativeJudgement true (.term scope domain) b}
      {first : Term host (.term scope domain) (decls.termExtension head) (pack left)}
      {next : Term host (.term scope domain) (decls.termExtension head) (pack right)}
      (same : Equation host first next) : Equation host (.lambda head first) (.lambda head next)
  | apply {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {A : Small c} {B : Small A.family.total} (family : Derivation _ B)
      {f g : Section (A.pi B)} {x y : Section A}
      {fl : NativeJudgement true scope f} {fr : NativeJudgement true scope g}
      {al : NativeJudgement true scope x} {ar : NativeJudgement true scope y}
      {firstFn : Term host scope decls (pack fl)} {nextFn : Term host scope decls (pack fr)}
      {firstArg : Term host scope decls (pack al)} {nextArg : Term host scope decls (pack ar)}
      (functions : Equation host firstFn nextFn) (arguments : Equation host firstArg nextArg) :
      Equation host (.apply family firstFn firstArg) (.apply family nextFn nextArg)
  | pair {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {A : Small c} {B : Small A.family.total} (family : Derivation _ B)
      {x y : Section A} {u : Section (B.reindex x.member)} {v : Section (B.reindex y.member)}
      {xl : NativeJudgement true scope x} {xr : NativeJudgement true scope y}
      {ul : NativeJudgement true scope u} {ur : NativeJudgement true scope v}
      {firstLeft : Term host scope decls (pack xl)} {nextLeft : Term host scope decls (pack xr)}
      {firstRight : Term host scope decls (pack ul)} {nextRight : Term host scope decls (pack ur)}
      (firsts : Equation host firstLeft nextLeft) (seconds : Equation host firstRight nextRight) :
      Equation host (.pair family firstLeft firstRight) (.pair family nextLeft nextRight)
  | first {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {A : Small c} {B : Small A.family.total} (head : Derivation c A)
      {x y : Section (A.sigma B)} {left : NativeJudgement true scope x} {right : NativeJudgement true scope y}
      {a : Term host scope decls (pack left)} {b : Term host scope decls (pack right)} (same : Equation host a b) :
      Equation host (.first head a) (.first head b)
  | second {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {A : Small c} {B : Small A.family.total} (tail : Derivation _ B)
      {x y : Section (A.sigma B)} {left : NativeJudgement true scope x} {right : NativeJudgement true scope y}
      {a : Term host scope decls (pack left)} {b : Term host scope decls (pack right)} (same : Equation host a b) :
      Equation host (.second tail a) (.second tail b)
  | path {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {A : DependentPaths.Ambient c} {x y : Section A}
      {left : NativeJudgement true scope.dimension x} {right : NativeJudgement true scope.dimension y}
      {a : Term host scope.dimension decls.dimensionExtension (pack left)}
      {b : Term host scope.dimension decls.dimensionExtension (pack right)} (same : Equation host a b) :
      Equation host (.path a) (.path b)
  | pathApply {c lineContext : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {A : Small lineContext} (form : Derivation lineContext A) (line : PathLine c A.family.projection)
      {x y : Section (line.fibrant A.kan)} {left : NativeJudgement true scope x} {right : NativeJudgement true scope y}
      {a : Term host scope decls (pack left)} {b : Term host scope decls (pack right)}
      (same : Equation host a b) (position : Map c DependentPaths.Interval) :
      Equation host (.pathApply form line a position) (.pathApply form line b position)
  | pathAt {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {ambient : DependentPaths.Ambient c} {left right : Section ambient}
      {firstEnds nextEnds : DependentPaths.Endpoints ambient}
      {firstSide : ∀ side, NativeJudgement true scope (firstEnds side)}
      {nextSide : ∀ side, NativeJudgement true scope (nextEnds side)}
      {leftProof : NativeJudgement true scope.dimension left} {rightProof : NativeJudgement true scope.dimension right}
      {a : ∀ side, Term host scope decls (pack (firstSide side))}
      {b : ∀ side, Term host scope decls (pack (nextSide side))}
      {firstBody : Term host scope.dimension decls.dimensionExtension (pack leftProof)}
      {nextBody : Term host scope.dimension decls.dimensionExtension (pack rightProof)}
      (ends : ∀ side, Equation host (a side) (b side)) (body : Equation host firstBody nextBody)
      (firstFit : DependentPaths.BoundaryMatches left firstEnds)
      (nextFit : DependentPaths.BoundaryMatches right nextEnds) :
      Equation host (.pathAt a firstBody firstFit) (.pathAt b nextBody nextFit)
  | kan {c : Presheaf.{0}} {n width : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      (faces : Fin width → DependentKan.Exterior c) {ambient : DependentPaths.Ambient c}
      (form : Derivation _ ambient)
      {firstCap nextCap : Section (ambient.reindex (DependentPaths.endpointSite c false))}
      {firstWalls nextWalls : DependentKan.Sides faces ambient}
      {firstCapProof : NativeJudgement true scope firstCap} {nextCapProof : NativeJudgement true scope nextCap}
      {firstWallProofs : ∀ i, NativeJudgement true (.dimension (.face scope (faces i).face)) (firstWalls i)}
      {nextWallProofs : ∀ i, NativeJudgement true (.dimension (.face scope (faces i).face)) (nextWalls i)}
      {a : Term host scope decls (pack firstCapProof)} {b : Term host scope decls (pack nextCapProof)}
      {left : ∀ i, Term host (.dimension (.face scope (faces i).face))
        (decls.faceExtension (faces i).face).dimensionExtension (pack (firstWallProofs i))}
      {right : ∀ i, Term host (.dimension (.face scope (faces i).face))
        (decls.faceExtension (faces i).face).dimensionExtension (pack (nextWallProofs i))}
      (caps : Equation host a b) (walls : ∀ i, Equation host (left i) (right i))
      (firstFit : DependentKan.Valid faces firstCap firstWalls) (nextFit : DependentKan.Valid faces nextCap nextWalls) :
      Equation host (.kan faces form a left firstFit) (.kan faces form b right nextFit)
  | glue {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      (formed : DependentGlue.Formation c) {firstBase nextBase : Section formed.input.base}
      {firstPart nextPart : Section formed.input.part}
      {firstBaseProof : NativeJudgement true scope firstBase} {nextBaseProof : NativeJudgement true scope nextBase}
      {firstPartProof : NativeJudgement true (.face scope formed.input.face) firstPart}
      {nextPartProof : NativeJudgement true (.face scope formed.input.face) nextPart}
      {a : Term host scope decls (pack firstBaseProof)} {b : Term host scope decls (pack nextBaseProof)}
      {left : Term host (.face scope formed.input.face) (decls.faceExtension _) (pack firstPartProof)}
      {right : Term host (.face scope formed.input.face) (decls.faceExtension _) (pack nextPartProof)}
      (base : Equation host a b) (part : Equation host left right)
      (firstFit : DependentGlue.Compatible formed.input firstBase firstPart)
      (nextFit : DependentGlue.Compatible formed.input nextBase nextPart) :
      Equation host (.glue formed a left firstFit) (.glue formed b right nextFit)
  | unglue {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      (formed : DependentGlue.Formation c) {left right : Section formed.type}
      {leftProof : NativeJudgement true scope left} {rightProof : NativeJudgement true scope right}
      {a : Term host scope decls (pack leftProof)} {b : Term host scope decls (pack rightProof)}
      (same : Equation host a b) : Equation host (.unglue formed a) (.unglue formed b)
  | russell {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {carrier : Small c} (meaning : Map carrier.family.total russellUniverse.{0})
      {firstCode nextCode : Section carrier}
      {firstCodeProof : NativeJudgement true scope firstCode} {nextCodeProof : NativeJudgement true scope nextCode}
      {firstValue : Section (DependentRussell.selected firstCode meaning)}
      {nextValue : Section (DependentRussell.selected nextCode meaning)}
      {firstValueProof : NativeJudgement true scope firstValue} {nextValueProof : NativeJudgement true scope nextValue}
      {first : Term host scope decls (pack firstCodeProof)} {next : Term host scope decls (pack nextCodeProof)}
      {a : Term host scope decls (pack firstValueProof)} {b : Term host scope decls (pack nextValueProof)}
      (codes : Equation host first next) (values : Equation host a b) :
      Equation host (.russell meaning first a) (.russell meaning next b)
  | piBeta {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {A : Small c} {B : Small A.family.total} (head : Derivation c A)
      {b : Section B} {a : Section A} {bodyProof : NativeJudgement true (.term scope A) b}
      {argProof : NativeJudgement true scope a}
      (body : Term host (.term scope A) (decls.termExtension head) (pack bodyProof))
      (arg : Term host scope decls (pack argProof))
      (written : MixedSubstitution.Code c (.term scope A) a.member) :
      Equation host (.apply bodyProof.formation (.lambda head body) arg) (.cut scope decls written body)
  | sigmaFirstBeta {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {A : Small c} {B : Small A.family.total} (tail : Derivation _ B)
      {x : Section A} {y : Section (B.reindex x.member)}
      {left : NativeJudgement true scope x} {right : NativeJudgement true scope y}
      (first : Term host scope decls (pack left)) (next : Term host scope decls (pack right)) :
      Equation host (.first left.formation (.pair tail first next)) first
  | sigmaSecondBeta {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {A : Small c} {B : Small A.family.total} (tail : Derivation _ B)
      {x : Section A} {y : Section (B.reindex x.member)}
      {left : NativeJudgement true scope x} {right : NativeJudgement true scope y}
      (first : Term host scope decls (pack left)) (next : Term host scope decls (pack right))
      (selected : right.formation = .pull tail x.member) :
      Equation host (.second tail (.pair tail first next)) next
  | pathBeta {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {ambient : DependentPaths.Ambient c} {value : Section ambient} {proof : NativeJudgement true scope.dimension value}
      (body : Term host scope.dimension decls.dimensionExtension (pack proof))
      (position : Map c DependentPaths.Interval)
      (written : MixedSubstitution.Code c scope.dimension (DependentPaths.siteMap position)) :
      Equation host (.pathApply proof.formation (DependentPaths.line (DependentPaths.computedEndpoints value))
        (.path body) position) (.cut scope decls written body)
  | glueBeta {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      (formed : DependentGlue.Formation c) {base : Section formed.input.base} {part : Section formed.input.part}
      {baseProof : NativeJudgement true scope base} {partProof : NativeJudgement true (.face scope formed.input.face) part}
      (whole : Term host scope decls (pack baseProof))
      (localPart : Term host (.face scope formed.input.face) (decls.faceExtension _) (pack partProof))
      (fit : DependentGlue.Compatible formed.input base part) (baseForm : baseProof.formation = formed.base) :
      Equation host (.unglue formed (.glue formed whole localPart fit)) whole
  | kanFull {c : Presheaf.{0}} {n width : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      (guards : Fin width → WrittenFace scope) {ambient : DependentPaths.Ambient c} (form : Derivation _ ambient)
      {capValue : Section (ambient.reindex (DependentPaths.endpointSite c false))}
      {wallValues : DependentKan.Sides (fun i => (guards i).interpret) ambient}
      {capProof : NativeJudgement true scope capValue}
      {wallProofs : ∀ i, NativeJudgement true (.dimension (.face scope (face guards i))) (wallValues i)}
      (cap : Term host scope decls (pack capProof))
      (walls : ∀ i, Term host (.dimension (.face scope (face guards i)))
        (decls.faceExtension (face guards i)).dimensionExtension (pack (wallProofs i)))
      (valid : DependentKan.Valid (fun i => (guards i).interpret) capValue wallValues)
      (index : Fin width) (full : CutBoundary.FullWall (guards index)) :
      Equation host (.kan (fun i => (guards i).interpret) form cap walls valid)
        (upperTerm guards form index full (walls index))
  | convert {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {prior next : CheckedFormedSystems.Formation host scope decls}
      (change : CheckedFormedSystems.Conversion host prior next)
      {x y : Section prior.type} {left : NativeJudgement true scope x} {right : NativeJudgement true scope y}
      {a : Term host scope decls (pack left)} {b : Term host scope decls (pack right)} (same : Equation host a b) :
      Equation host (.convert change a) (.convert change b)
  | present {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {prior next : Small c} (form : Derivation c next)
      (comparison : FormationCompiler.Comparison prior next (Map.identityMap c))
      {x y : Section prior} {left : NativeJudgement true scope x} {right : NativeJudgement true scope y}
      {a : Term host scope decls (pack left)} {b : Term host scope decls (pack right)} (same : Equation host a b) :
      Equation host (.present form comparison a) (.present form comparison b)

private theorem parts {type : Small c} {first next : Section type}
    {left : NativeJudgement true scope first} {right : NativeJudgement true scope next}
    (same : (pack left).inferredMember.unital = (pack right).inferredMember.unital) :
    first = next ∧ left.formation.unital = right.formation.unital := by
  change InferredMember.mk type first left.formation.unital =
    InferredMember.mk type next right.formation.unital at same
  have fields := (InferredMember.mk.injEq ..).mp same
  exact ⟨eq_of_heq fields.2.1, eq_of_heq fields.2.2⟩

private theorem members_heq {firstType nextType : Small c} {first : Section firstType} {next : Section nextType}
    {left : NativeJudgement true scope first} {right : NativeJudgement true scope next}
    (same : (pack left).inferredMember.unital = (pack right).inferredMember.unital) :
    HEq first next := by
  change InferredMember.mk firstType first left.formation.unital =
    InferredMember.mk nextType next right.formation.unital at same
  exact ((InferredMember.mk.injEq ..).mp same).2.1

/-- This simultaneous readback of an actual recursive derivation
retains type, whole term and the unital formation in every context. -/
theorem Equation.reads {left right : NativeCutProof scope}
    {first : Term host scope decls left} {next : Term host scope decls right} (equation : Equation host first next) :
    left.inferredMember.unital = right.inferredMember.unital := by
  induction equation with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ first next => exact first.trans next
  | lexical left right found =>
    have actual := found.observe_eq
    rw [← observe_exact, ← observe_exact, left.accepts, right.accepts] at actual
    rw [NativeCutProof.ofReading_inferred_exact, NativeCutProof.ofReading_inferred_exact, Option.some.inj actual]
  | fullFace table _ i => exact NativeCutProof.symmetricCutSpecialization_iff_unital.mp (NativeSystemProofTables.full_branch table i)
  | systems left right _ _ _ overlaps =>
    have same := NativeSystemProofTables.cross_cover left right fun i j =>
      NativeCutProof.symmetricCutSpecialization_iff_unital.mpr (overlaps i j)
    exact congrArg (fun value => InferredMember.mk _ value _) same
  | @cut _ _ _ _ _ _ _ _ change _ _ _ _ _ _ ih =>
    exact InferredMember.onPullback_preserves_unital ih change
  | cutIdentity body written =>
    rw [NativeCutProof.underSubstitution_inferred_exact]
    exact InferredMember.unital_pull_identity _
  | cutFusion mid midDecls target targetDecls first next body =>
    rw [NativeCutProof.underSubstitution_inferred_exact, NativeCutProof.underSubstitution_inferred_exact,
      NativeCutProof.underSubstitution_inferred_exact]
    exact InferredMember.unital_pull_compose _ _ _
  | lambda head _ ih =>
    obtain ⟨sameMember, sameForm⟩ := parts ih
    exact (congrArg (fun value => InferredMember.mk _ (DependentPiSigma.lambda value) (.pi head.unital _)) sameMember).trans
      (congrArg (fun form => InferredMember.mk _ _ (.pi head.unital form)) sameForm)
  | apply family _ _ functions arguments =>
    cases (parts functions).1
    cases (parts arguments).1
    rfl
  | pair family _ _ firsts seconds =>
    obtain ⟨sameFirst, sameFormation⟩ := parts firsts
    cases sameFirst
    have sameSecond := eq_of_heq (members_heq seconds)
    cases sameSecond
    exact congrArg (fun form => InferredMember.mk _ _ (.sigma form family.unital)) sameFormation
  | first head _ ih =>
    cases (parts ih).1
    rfl
  | second tail _ ih =>
    cases (parts ih).1
    rfl
  | path _ ih =>
    obtain ⟨sameMember, sameFormation⟩ := parts ih
    cases sameMember
    exact congrArg (fun form => InferredMember.mk _ _ (DependentPaths.formPath form _)) sameFormation
  | pathApply form line _ position ih =>
    cases (parts ih).1
    rfl
  | pathAt _ _ _ _ ends body =>
    have sameEnds := funext (fun side => (parts (ends side)).1)
    cases sameEnds
    obtain ⟨sameMember, sameFormation⟩ := parts body
    cases sameMember
    exact congrArg (fun form => InferredMember.mk _ _ (DependentPaths.formPath form _)) sameFormation
  | kan faces form _ _ _ _ caps walls =>
    have sameWalls := funext (fun i => (parts (walls i)).1)
    cases sameWalls
    cases (parts caps).1
    rfl
  | glue formed _ _ _ _ base part =>
    cases (parts base).1
    cases (parts part).1
    rfl
  | unglue formed _ ih =>
    cases (parts ih).1
    rfl
  | russell meaning _ _ codes values =>
    cases (parts codes).1
    cases eq_of_heq (members_heq values)
    rfl
  | piBeta head body arg written =>
    exact congrArg (fun value => InferredMember.mk _ value _) (section_eq_of_member (pi_beta _ _))
  | sigmaFirstBeta tail first next =>
    exact congrArg (fun value => InferredMember.mk _ value _) (section_eq_of_member (sigma_beta_first _ _))
  | @sigmaSecondBeta _ _ scope _ _ _ tail x y left right first next selected =>
    change (InferredMember.mk _ (sigmaSecond (pairTerm x y)) _).unital =
      (InferredMember.mk _ y right.formation).unital
    rw [selected]
    exact congrArg InferredMember.unital (Typed.sigma_beta_second_observation (scope := scope) tail x y)
  | @pathBeta _ _ _ _ _ _ proof body position written =>
    have actual := NativeCutProof.ComputedPathBeta.preserves_inferredMember
      (.contract proof.normalizeCuts position written)
    have formed : proof.normalizeCuts.allowCuts.formation = proof.formation := by
      rw [← proof.normalizeCuts.allowCuts.eliminate_formation, NativeJudgement.allowCuts_eliminate,
        NativeJudgement.normalizeCuts_formation]
    simp only [NativeCutProof.computedPathRedex, NativeCutProof.computedPathCut, NativeCutProof.inferredMember,
      NativeJudgement.formation, formed, NativeJudgement.normalizeCuts_formation] at actual
    exact congrArg InferredMember.unital actual
  | @glueBeta _ _ _ _ formed base part baseProof partProof whole localPart fit baseForm =>
    change (InferredMember.mk _ (DependentGlue.unglue formed.input
      (DependentGlue.introduce formed.input formed.extension base part fit)) formed.base).unital =
        (InferredMember.mk _ base baseProof.formation).unital
    rw [baseForm]
    exact congrArg (fun value => (InferredMember.mk _ value formed.base).unital)
      (section_eq_of_member (DependentGlue.unglue_beta formed.input formed.extension base part fit))
  | @kanFull _ _ _ _ decls guards _ form _ _ capProof wallProofs _ _ valid index full =>
    exact congrArg InferredMember.unital (kanFull_exact (decls := decls) guards form
      (capProof := capProof) (wallProofs := wallProofs) valid index full)
  | convert change _ ih =>
    cases (parts ih).1
    rfl
  | present form comparison _ ih =>
    cases (parts ih).1
    rfl

/-- Equality derivations now replay as actual native conversion of
the compiled terms, including nested system equations. -/
theorem Equation.replays {left right : NativeCutProof scope}
    {first : Term host scope decls left} {next : Term host scope decls right} (equation : Equation host first next) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization left right :=
  NativeCutProof.symmetricCutSpecialization_iff_unital.mpr equation.reads

theorem Equation.cutFree_reads {left right : NativeCutProof scope}
    {first : Term host scope decls left} {next : Term host scope decls right} (equation : Equation host first next) :
    first.lower.inferredMember.unital = next.lower.inferredMember.unital := by
  rw [first.lower_reads, next.lower_reads]
  exact equation.reads

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms
