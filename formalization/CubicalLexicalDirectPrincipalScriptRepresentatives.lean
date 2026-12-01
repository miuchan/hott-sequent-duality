import CubicalLexicalDirectScriptReplay
import CubicalLexicalDirectCanonicalLambdaEnumeration

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open FormationCompiler (Derivation)
open Lexical (SubstitutionContext)
open ScheduledRussellProducts (Small)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

private inductive UnaryHead
  | first | second | unglue

private def UnaryHead.plug (head : UnaryHead) (body : CutSource scope decls) : CutSource scope decls :=
  match head with
  | .first => .first body
  | .second => .second body
  | .unglue => .unglue body

/-- This view leaves every head formation and ordered scope intact.
Only the immediate term operands are read in their script classes. -/
private inductive HeadView (scope : Telescope context count) (decls : VariableDeclarations scope) where
  | other
  | unary (tag : UnaryHead) (operand : ScriptClass scope decls)
  | pair {domain : Small context} {family : Small domain.family.total}
      (head : Derivation context domain) (tail : Derivation _ family)
      (lhs rhs : ScriptClass scope decls)
  | glue (formed : DependentGlue.Formation context) (base : ScriptClass scope decls)
      (part : ScriptClass (.face scope formed.input.face) (decls.faceExtension formed.input.face))
  | kan {arity : Nat} (family : Expr .formation count (scope.dimensionCount + 1))
      (cap : ScriptClass scope decls) (guards : Fin arity → WrittenFace scope)
      (walls : (i : Fin arity) → ScriptClass (.dimension (.face scope (guards i).interpret.face))
        (decls.faceExtension (guards i).interpret.face).dimensionExtension)

private def headView (term : CutSource scope decls) : HeadView scope decls :=
  match term with
  | .first body => .unary .first (scriptClass body)
  | .second body => .unary .second (scriptClass body)
  | .unglue body => .unary .unglue (scriptClass body)
  | .pair head tail lhs rhs => .pair head tail (scriptClass lhs) (scriptClass rhs)
  | .glue formed base part => .glue formed (scriptClass base) (scriptClass part)
  | .compose family cap guards walls => .kan family (scriptClass cap) guards (fun i => scriptClass (walls i))
  | _ => .other

private theorem ScriptEquivalent.classEq {first next : CutSource scope decls}
    (same : ScriptEquivalent first next) : scriptClass first = scriptClass next :=
  Quotient.sound (s := scriptSetoid scope decls) same

private theorem scriptEquivalent_of_classEq {first next : CutSource scope decls}
    (same : scriptClass first = scriptClass next) : ScriptEquivalent first next :=
  Quotient.exact (s := scriptSetoid scope decls) same

private theorem ScriptEquivalent.headView_eq {first next : CutSource scope decls}
    (same : ScriptEquivalent first next) : headView first = headView next := by
  induction same with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ lhs rhs => exact lhs.trans rhs
  | first operand _ | second operand _ | unglue operand _ =>
    simp only [headView, operand.classEq]
  | pair _ _ left right _ _ => simp only [headView, left.classEq, right.classEq]
  | glue _ base part _ _ => simp only [headView, base.classEq, part.classEq]
  | compose _ _ cap walls _ _ =>
    have table := funext (fun i => (walls i).classEq)
    simp only [headView, cap.classEq, table]
  | _ => rfl

private theorem headView_plug (tag : UnaryHead) (body : CutSource scope decls) :
    headView (tag.plug body) = .unary tag (scriptClass body) := by
  cases tag <;> rfl

private theorem ScriptEquivalent.unaryShape (tag : UnaryHead) {body recoded : CutSource scope decls}
    (same : ScriptEquivalent (tag.plug body) recoded) :
    ∃ next, recoded = tag.plug next ∧ ScriptEquivalent body next := by
  have viewed := same.headView_eq
  rw [headView_plug] at viewed
  cases recoded <;> simp only [headView] at viewed
  case first operand =>
    obtain ⟨rfl, equivalent⟩ := HeadView.unary.inj viewed
    exact ⟨operand, rfl, scriptEquivalent_of_classEq equivalent⟩
  case second operand =>
    obtain ⟨rfl, equivalent⟩ := HeadView.unary.inj viewed
    exact ⟨operand, rfl, scriptEquivalent_of_classEq equivalent⟩
  case unglue operand =>
    obtain ⟨rfl, equivalent⟩ := HeadView.unary.inj viewed
    exact ⟨operand, rfl, scriptEquivalent_of_classEq equivalent⟩
  all_goals cases viewed

private theorem ScriptEquivalent.pairShape {domain : Small context} {family : Small domain.family.total}
    {head : Derivation context domain} {tail : Derivation _ family}
    {lhs rhs recoded : CutSource scope decls} (same : ScriptEquivalent (.pair head tail lhs rhs) recoded) :
    ∃ lhs' rhs', recoded = .pair head tail lhs' rhs' ∧ ScriptEquivalent lhs lhs' ∧ ScriptEquivalent rhs rhs' := by
  have viewed := same.headView_eq
  cases recoded <;> simp only [headView] at viewed
  case pair nextHead nextTail nextLhs nextRhs =>
    obtain ⟨rfl, families, heads, tails, left, right⟩ := HeadView.pair.inj viewed
    cases eq_of_heq families
    cases eq_of_heq heads
    cases eq_of_heq tails
    exact ⟨_, _, rfl, scriptEquivalent_of_classEq left, scriptEquivalent_of_classEq right⟩
  all_goals cases viewed

private theorem ScriptEquivalent.glueShape {formed : DependentGlue.Formation context}
    {base recoded : CutSource scope decls}
    {part : CutSource (.face scope formed.input.face) (decls.faceExtension formed.input.face)}
    (same : ScriptEquivalent (.glue formed base part) recoded) :
    ∃ base' part', recoded = .glue formed base' part' ∧ ScriptEquivalent base base' ∧ ScriptEquivalent part part' := by
  have viewed := same.headView_eq
  cases recoded <;> simp only [headView] at viewed
  case glue nextFormed nextBase nextPart =>
    obtain ⟨rfl, baseEq, partEq⟩ := HeadView.glue.inj viewed
    exact ⟨_, _, rfl, scriptEquivalent_of_classEq baseEq, scriptEquivalent_of_classEq (eq_of_heq partEq)⟩
  all_goals cases viewed

private theorem ScriptEquivalent.kanShape {arity : Nat}
    {family : Expr .formation count (scope.dimensionCount + 1)} {cap recoded : CutSource scope decls}
    {guards : Fin arity → WrittenFace scope} {walls : (i : Fin arity) → WallSource (decls := decls) guards i}
    (same : ScriptEquivalent (.compose family cap guards walls) recoded) :
    ∃ (cap' : CutSource scope decls) (walls' : (i : Fin arity) → WallSource (decls := decls) guards i),
      recoded = .compose family cap' guards walls' ∧ ScriptEquivalent cap cap' ∧
        ∀ i, ScriptEquivalent (walls i) (walls' i) := by
  have viewed := same.headView_eq
  cases recoded <;> simp only [headView] at viewed
  case compose nextArity nextFamily nextGuards nextCap nextWalls =>
    obtain ⟨rfl, rfl, capEq, guardEq, wallEq⟩ := HeadView.kan.inj viewed
    cases eq_of_heq guardEq
    refine ⟨_, _, rfl, scriptEquivalent_of_classEq capEq, fun i => ?_⟩
    exact scriptEquivalent_of_classEq (congrFun (eq_of_heq wallEq) i)
  all_goals cases viewed

/-- Actual dependent projections and unglue contractions can start
from any equivalent writer of the source's cut scripts. -/
def IsDependentProjectionSource (source : CutSource scope decls) : Prop :=
  match source with
  | .first (.pair _ _ _ _) | .second (.pair _ _ _ _) | .unglue (.glue _ _ _) => True
  | _ => False

/-- The view recovers the literal dependent domain, motive and face
formations. Replaying check evidence keeps the section selecting
the second fibre and the original Glue boundary witnesses. -/
theorem PrincipalRoot.replayDependentProjection {source target recoded : CutSource scope decls}
    (move : PrincipalRoot host source target) (projection : IsDependentProjectionSource source)
    (same : ScriptEquivalent source recoded) :
    ∃ target', PrincipalRoot host recoded target' ∧ ScriptEquivalent target target' := by
  cases move with
  | first premise formed =>
    obtain ⟨_, rfl, operand⟩ := same.unaryShape .first
    obtain ⟨_, _, rfl, lhs, rhs⟩ := operand.pairShape
    obtain ⟨step, _, target⟩ := replayFirst_on_scripts premise lhs rhs formed
    exact ⟨_, step, target⟩
  | second premise formed =>
    obtain ⟨_, rfl, operand⟩ := same.unaryShape .second
    obtain ⟨_, _, rfl, lhs, rhs⟩ := operand.pairShape
    obtain ⟨step, _, target⟩ := replaySecond_on_scripts premise lhs rhs formed
    exact ⟨_, step, target⟩
  | unglue premise formed base part =>
    obtain ⟨_, rfl, operand⟩ := same.unaryShape .unglue
    obtain ⟨_, _, rfl, left, right⟩ := operand.glueShape
    obtain ⟨step, _, target⟩ := replayUnglue_on_scripts premise formed base part left right
    exact ⟨_, step, target⟩
  | unglueIdentity premise base part identity =>
    obtain ⟨_, rfl, operand⟩ := same.unaryShape .unglue
    obtain ⟨_, _, rfl, left, right⟩ := operand.glueShape
    obtain ⟨step, _, target⟩ := replayUnglueIdentity_on_scripts premise base part identity left right
    exact ⟨_, step, target⟩
  | _ => exact projection.elim

/-- Every checked principal root can be replayed from any member of
its source script class, with a target in the original target class.
The Kan case retains the exact ordered guards, each wall's scoped
formation and the original selected endpoint conversion. -/
theorem PrincipalRoot.replayRepresentative {source target recoded : CutSource scope decls}
    (move : PrincipalRoot host source target) (same : ScriptEquivalent source recoded) :
    ∃ target', PrincipalRoot host recoded target' ∧ ScriptEquivalent target target' := by
  by_cases projection : IsDependentProjectionSource source
  · exact move.replayDependentProjection projection same
  by_cases path : IsPathPrincipalSource source
  · exact move.replayPathRepresentative path same
  cases move with
  | lambda body argument chosen script =>
    have canonical := FixedLambdaRoot.beta body argument chosen
    obtain ⟨target', checked, targets⟩ := canonical.replay same
    have initial := PrincipalRoot.lambda_classes_eq (.lambda body argument chosen script) canonical.toPrincipal
    exact ⟨target', checked.toPrincipal, (scriptEquivalent_of_classEq initial).trans targets⟩
  | kanFull family cap walls boundary index full wallType upperType offered =>
    obtain ⟨newCap, newWalls, rfl, caps, wallScripts⟩ := same.kanShape
    obtain ⟨step, _, target⟩ := replayFullKan_on_scripts family cap walls boundary caps wallScripts index full
      wallType upperType offered
    exact ⟨_, step, target⟩
  | _ => first | exact (projection True.intro).elim | exact (path True.intro).elim

/-- One genuine principal contraction between script classes. -/
def PrincipalRootClassStep (host : Host) (source target : ScriptClass scope decls) : Prop :=
  ∃ first next, PrincipalRoot host first next ∧ scriptClass first = source ∧ scriptClass next = target

/-- It is immaterial which concrete representative is rechecked at
the root. Its target class is exact, without an extra administrative
step or appeal to equality of observations alone. -/
theorem principalRootClassStep_iff (host : Host) (source : CutSource scope decls) (target : ScriptClass scope decls) :
    PrincipalRootClassStep host (scriptClass source) target ↔
      ∃ found, PrincipalRoot host source found ∧ scriptClass found = target := by
  constructor
  · rintro ⟨first, next, checked, sourceEq, targetEq⟩
    obtain ⟨found, root, targetScripts⟩ := checked.replayRepresentative (scriptEquivalent_of_classEq sourceEq)
    exact ⟨found, root, targetScripts.classEq.symm.trans targetEq⟩
  · rintro ⟨found, checked, targetEq⟩
    exact ⟨source, found, checked, rfl, targetEq⟩

namespace DependentScriptExample

open LexicalSubstitution (Geometry)
open PresheafNat (terminal naturals fibrantNat discreteMotive)
open PathConfluenceObstruction (eqIso registry)

private def natAt (context : Presheaf.{0}) : Small context :=
  fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩

private def seven (scope : Telescope context count) : SurfaceReading scope :=
  let member : Section (natAt context) := ⟨⟨fun site => ⟨site, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  .ofDecorated (.given (.given (natAt context)) member)

private def domain (context : Presheaf.{0}) : Small context :=
  (natAt context).reindex (Map.identityMap context)

private def head (context : Presheaf.{0}) : Derivation context (domain context) :=
  .pull (.given (natAt context)) (Map.identityMap context)

private def pulled (scope : Telescope context count) : SurfaceReading scope :=
  (seven scope).pull scope (Map.identityMap context)

private def left (scope : Telescope context count) : SurfaceAt scope (head context) :=
  ⟨_, .convert (head context) (FibrantIso.identity _) (pulled scope).term, rfl⟩

private def family (context : Presheaf.{0}) : Small (domain context).family.total :=
  (discreteMotive (fun n => Fin (n + 1))).reindex (⟨fun value => value.2, fun _ _ => rfl⟩ : Map (domain context).family.total naturals)

private def tail (context : Presheaf.{0}) : Derivation _ (family context) :=
  .given (family context)

private def fibre (scope : Telescope context count) : Small context :=
  (family context).reindex (left scope).member.member

private def fibreForm (scope : Telescope context count) : Derivation context (fibre scope) :=
  .pull (tail context) (left scope).member.member

private def rightRaw (scope : Telescope context count) : SurfaceReading scope :=
  let sixth : Section (fibre scope) :=
    ⟨⟨fun site => ⟨site, (⟨6, by decide⟩ : Fin 8)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  .ofDecorated (.given (fibreForm scope) sixth)

private def right (scope : Telescope context count) : SurfaceAt scope (fibreForm scope) :=
  ⟨_, .convert (fibreForm scope) (FibrantIso.identity _) (rightRaw scope).term, rfl⟩

private noncomputable def exampleHost : Host where
  lexical :=
    { conversions := registry
      typeName scope _ := some ⟨fibre scope, fibreForm scope⟩
      termName scope label := some (if label == 7 then seven scope else rightRaw scope)
      pathHead _ := none
      pathBoundary _ := none
      glueBoundary _ := none
      kanBoundary _ _ := none }
  name _ _ := none
  meaning _ _ _ := none
  extension := fun {_context} {_count} _ {_part} {_base} _ _ => none

private theorem identityQuery (first next : Derivation context type) :
    registry.query first next = some (FibrantIso.identity type) := by
  classical
  change (if same : type = type then some (eqIso same) else none) = _
  exact dite_eq_left rfl

private abbrev site := Telescope.term (Telescope.empty terminal) fibrantNat
private abbrev exampleDecls := VariableDeclarations.default site

private def substitution (label : Nat) : LexicalSubstitution 1 site.dimensionCount 1 site.dimensionCount :=
  ⟨fun _ => .name label, BoundSides.CubeSub.identity⟩

private def geometry (label : Nat) : Geometry site site (substitution label) :=
  Geometry.ofMap (Map.identityMap _) (fun index => Fin.elim0 index)

private def writtenCut (label : Nat) : SubstitutionContext :=
  ⟨site, site, substitution label, geometry label, exampleDecls, exampleDecls⟩

private def lhs (label : Nat) : CutSource site exampleDecls := .cut (writtenCut label) (.name 7)
private abbrev rhs : CutSource site exampleDecls := .name 6

private def checkedPair (label : Nat) : PairPremises exampleHost (head _) (tail _) (lhs label) rhs where
  firstReading := pulled site
  secondReading := rightRaw site
  left := left site
  right := right site
  firstAccepted := .cut (.name rfl)
  secondAccepted := .name rfl
  leftSelected := ((pulled site).coerce_exact registry (head _) (left site)).mpr
    ⟨FibrantIso.identity _, identityQuery _ _, rfl⟩
  rightSelected := ((rightRaw site).coerce_exact registry (fibreForm site) (right site)).mpr
    ⟨FibrantIso.identity _, identityQuery _ _, rfl⟩

private def projection (label : Nat) : CutSource site exampleDecls :=
  .second (.pair (head _) (tail _) (lhs label) rhs)
private abbrev target : CutSource site exampleDecls := .ascribeBuilt (.name 8) rhs

private theorem secondBefore : PrincipalRoot exampleHost (projection 0) target :=
  .second (checkedPair 0) (.typeName rfl)

private theorem differentScripts : ScriptEquivalent (projection 0) (projection 7) :=
  .second (.pair (head _) (tail _)
    (.cut (writtenCut 0) (substitution 7) (geometry 7) rfl (.refl _)) (.refl _))

/-- Recode the actual first cut while retaining its interpretation
map. The literal second-projection step still selects the checked
section six at the fibre picked by seven. -/
theorem selected_fin_eight_survives_reencoding :
    projection 0 ≠ projection 7 ∧
    ∃ changed, PrincipalRoot exampleHost (projection 7) changed ∧ ScriptEquivalent target changed ∧
      observe exampleHost changed = some ⟨fibre site, (right site).member, fibreForm site⟩ ∧
      (fibre site).family.fibre (d := 0) ⟨(), (0 : Nat)⟩ = Fin 8 ∧
      ((right site).member.member.apply (d := 0) ⟨(), (0 : Nat)⟩).2.val = 6 := by
  constructor
  · intro same
    have scriptCosts := congrArg betaScriptCost same
    change 0 = 1 at scriptCosts
    cases scriptCosts
  · obtain ⟨changed, step, scripts⟩ := secondBefore.replayRepresentative differentScripts
    refine ⟨changed, step, scripts, ?_, rfl, rfl⟩
    have targetAt : Derives exampleHost target (.ofDecorated (right site).term) :=
      .ascribeBuilt (.typeName rfl) (checkedPair 0).secondAccepted (checkedPair 0).rightSelected
    rw [← observe_exact, ← scripts.eliminate_eq exampleHost, targetAt.accepts]
    exact congrArg some (SurfaceAt.literalReading (right site))

end DependentScriptExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
