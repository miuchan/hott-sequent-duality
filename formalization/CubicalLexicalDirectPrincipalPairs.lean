import CubicalLexicalDirectCuts
import CubicalRawOrdinaryReduction
import CubicalLexicalConversionRequirements
import CubicalParameterPathConfluenceObstruction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {domain : Small context} {family : Small domain.family.total}

/-- The two operands are read recursively. The second conversion is
queried at the fibre determined by the converted first reading. -/
structure PairPremises (host : Host) (head : Derivation context domain) (tail : Derivation _ family)
    (lhs rhs : CutSource scope decls) where
  firstReading : SurfaceReading scope
  secondReading : SurfaceReading scope
  left : SurfaceAt scope head
  right : SurfaceAt scope (.pull tail left.member.member)
  firstAccepted : Derives host lhs firstReading
  leftSelected : firstReading.coerce host.lexical.conversions head = some left
  secondAccepted : Derives host rhs secondReading
  rightSelected : secondReading.coerce host.lexical.conversions (.pull tail left.member.member) = some right

namespace PairPremises

variable {host : Host} {head : Derivation context domain} {tail : Derivation _ family} {lhs rhs : CutSource scope decls}
variable (source : PairPremises host head tail lhs rhs)

def pairReading : SurfaceReading scope :=
  .ofDecorated (.pair tail source.left.term source.right.term)

def firstReadingOfPair : SurfaceReading scope :=
  .ofDecorated (.first source.left.term.read.formation (.pair tail source.left.term source.right.term))

def secondReadingOfPair : SurfaceReading scope :=
  .ofDecorated (.second tail (.pair tail source.left.term source.right.term))

theorem derivesPair : Derives host (.pair head tail lhs rhs) source.pairReading :=
  .pair source.firstAccepted source.leftSelected source.secondAccepted source.rightSelected

theorem derivesFirst : Derives host (.first (.pair head tail lhs rhs)) source.firstReadingOfPair :=
  .first source.derivesPair rfl

theorem derivesSecond : Derives host (.second (.pair head tail lhs rhs)) source.secondReadingOfPair :=
  .second source.derivesPair rfl

theorem first_eliminate : eliminate host (.first (.pair head tail lhs rhs)) = some source.firstReadingOfPair :=
  source.derivesFirst.accepts

theorem second_eliminate : eliminate host (.second (.pair head tail lhs rhs)) = some source.secondReadingOfPair :=
  source.derivesSecond.accepts

/-- The projection has the literal domain formation and the converted
left section given by the independently compiled left operand. -/
theorem first_exact_reading : source.firstReadingOfPair.inferredMember = ⟨domain, source.left.member, head⟩ := by
  change InferredMember.mk _ (sigmaFirst (pairTerm source.left.member source.right.member)) source.left.term.read.formation = _
  rw [source.left.formation]
  exact congrArg (fun member => InferredMember.mk _ member head)
    (section_eq_of_member (sigma_beta_first source.left.member source.right.member))

/-- Equality is of the entire inferred triple. In particular the
second projection's formation is literally the pull along the selected
left section, even though evaluation first uses the first projection. -/
theorem second_exact_reading : source.secondReadingOfPair.inferredMember =
    ⟨family.reindex source.left.member.member, source.right.member, .pull tail source.left.member.member⟩ :=
  Typed.sigma_beta_second_observation (scope := scope) tail source.left.member source.right.member

theorem first_compile : compile host (.first (.pair head tail lhs rhs)) = some (.decorated source.firstReadingOfPair.term) :=
  congrArg (Option.map _) source.first_eliminate

theorem second_compile : compile host (.second (.pair head tail lhs rhs)) = some (.decorated source.secondReadingOfPair.term) :=
  congrArg (Option.map _) source.second_eliminate

theorem first_compiler_reading (receiver : Conversions) :
    (compile host (.first (.pair head tail lhs rhs))).bind (ParameterSurface.infer receiver) =
      some ((SurfaceReading.ofDecorated source.left.term).inferredMember) := by
  rw [source.first_compile]
  change some source.firstReadingOfPair.inferredMember = _
  rw [source.first_exact_reading]
  exact congrArg some (congrArg (InferredMember.mk _ source.left.member) source.left.formation.symm)

theorem second_compiler_reading (receiver : Conversions) :
    (compile host (.second (.pair head tail lhs rhs))).bind (ParameterSurface.infer receiver) =
      some ((SurfaceReading.ofDecorated source.right.term).inferredMember) := by
  rw [source.second_compile]
  change some source.secondReadingOfPair.inferredMember = _
  rw [source.second_exact_reading]
  exact congrArg some (congrArg (InferredMember.mk _ source.right.member) source.right.formation.symm)

include source in
/-- If the written target type presents the selected domain, the
first principal projection and an independently compiled ascription
of the original left operand have exactly the same native reading. -/
theorem first_reascription {written : Expr .formation count scope.dimensionCount}
    {canonical : Option (ExpectedType.StandardPathHead ⟨domain, head⟩)}
    (formed : Forms host scope decls written ⟨⟨domain, head⟩, canonical⟩) (receiver : Conversions) :
    (compile host (.first (.pair head tail lhs rhs))).bind (ParameterSurface.infer receiver) =
      (compile host (.ascribeBuilt written lhs)).bind (ParameterSurface.infer receiver) := by
  have operand : Derives host (.ascribeBuilt written lhs) (.ofDecorated source.left.term) :=
    .ascribeBuilt formed source.firstAccepted source.leftSelected
  have compiled : compile host (.ascribeBuilt written lhs) = some (.decorated source.left.term) :=
    congrArg (Option.map _) operand.accepts
  rw [compiled]
  exact source.first_compiler_reading receiver

/-- The right operand can be re-ascribed in the written formation of
its actual selected fibre. The pair's original conversion already
provides the registry answer for checking this ascription. -/
theorem second_reascription {written : Expr .formation count scope.dimensionCount}
    {canonical : Option (ExpectedType.StandardPathHead ⟨_, .pull tail source.left.member.member⟩)}
    (formed : Forms host scope decls written ⟨⟨_, .pull tail source.left.member.member⟩, canonical⟩)
    (receiver : Conversions) :
    (compile host (.second (.pair head tail lhs rhs))).bind (ParameterSurface.infer receiver) =
      (compile host (.ascribeBuilt written rhs)).bind (ParameterSurface.infer receiver) := by
  have operand : Derives host (.ascribeBuilt written rhs) (.ofDecorated source.right.term) :=
    .ascribeBuilt formed source.secondAccepted source.rightSelected
  have compiled : compile host (.ascribeBuilt written rhs) = some (.decorated source.right.term) :=
    congrArg (Option.map _) operand.accepts
  rw [compiled]
  exact source.second_compiler_reading receiver

end PairPremises

/-- Invert the actual pair compiler. Each nested operand also comes
with its exact source derivation and selected conversion. -/
theorem eliminate_pair_iff (host : Host) (head : Derivation context domain) (tail : Derivation _ family)
    (lhs rhs : CutSource scope decls) (reading : SurfaceReading scope) :
    eliminate host (.pair head tail lhs rhs) = some reading ↔
      ∃ checked : PairPremises host head tail lhs rhs, checked.pairReading = reading := by
  constructor
  · intro accepted
    cases (eliminate_iff host (.pair head tail lhs rhs) reading).mp accepted with
    | pair first left second right => exact ⟨⟨_, _, _, _, first, left, second, right⟩, rfl⟩
  · rintro ⟨checked, rfl⟩
    exact checked.derivesPair.accepts

/-- A successful first projection of a literal pair exposes the same
converted operand premises as the pair itself. -/
theorem eliminate_first_pair_iff (host : Host) (head : Derivation context domain) (tail : Derivation _ family)
    (lhs rhs : CutSource scope decls) (reading : SurfaceReading scope) :
    eliminate host (.first (.pair head tail lhs rhs)) = some reading ↔
      ∃ checked : PairPremises host head tail lhs rhs, checked.firstReadingOfPair = reading := by
  constructor
  · intro accepted
    have selected := accepted
    rw [eliminate] at selected
    obtain ⟨prior, pairAccepted, _⟩ := Option.bind_eq_some_iff.mp selected
    obtain ⟨checked, _⟩ := (eliminate_pair_iff host head tail lhs rhs prior).mp pairAccepted
    exact ⟨checked, Option.some.inj (checked.first_eliminate.symm.trans accepted)⟩
  · rintro ⟨checked, rfl⟩
    exact checked.first_eliminate

/-- A successful second projection exposes the very converted first
section that determined the checked fibre of the second operand. -/
theorem eliminate_second_pair_iff (host : Host) (head : Derivation context domain) (tail : Derivation _ family)
    (lhs rhs : CutSource scope decls) (reading : SurfaceReading scope) :
    eliminate host (.second (.pair head tail lhs rhs)) = some reading ↔
      ∃ checked : PairPremises host head tail lhs rhs, checked.secondReadingOfPair = reading := by
  constructor
  · intro accepted
    have selected := accepted
    rw [eliminate] at selected
    obtain ⟨prior, pairAccepted, _⟩ := Option.bind_eq_some_iff.mp selected
    obtain ⟨checked, _⟩ := (eliminate_pair_iff host head tail lhs rhs prior).mp pairAccepted
    exact ⟨checked, Option.some.inj (checked.second_eliminate.symm.trans accepted)⟩
  · rintro ⟨checked, rfl⟩
    exact checked.second_eliminate

namespace ConvertedDomainExample

open PresheafNat (terminal naturals fibrantNat discreteMotive)
open PathConfluenceObstruction (eqIso registry)

private abbrev root := Telescope.empty terminal
private def declarations := VariableDeclarations.default root
private abbrev head : Derivation terminal fibrantNat := .given fibrantNat
private def index : Map fibrantNat.family.total naturals := ⟨fun value => value.2, fun _ _ => rfl⟩
private def fibreType : Small fibrantNat.family.total := (discreteMotive (fun n => Fin (n + 1))).reindex index
private abbrev tail : Derivation fibrantNat.family.total fibreType := .given fibreType

private def swap (n : Nat) : Nat := if n = 3 then 7 else if n = 7 then 3 else n

private theorem swap_twice (n : Nat) : swap (swap n) = n := by
  by_cases three : n = 3
  · subst n
    rfl
  by_cases seven : n = 7
  · subst n
    rfl
  simp [swap, three, seven]

private def swapMap : FamilyMap fibrantNat.family.projection fibrantNat.family.projection (Map.identityMap terminal) where
  value := ⟨fun value => ⟨value.1, swap value.2⟩, fun _ _ => rfl⟩
  over _ := rfl

private def swapIso : FibrantIso fibrantNat fibrantNat where
  forward := swapMap
  backward := swapMap
  backward_forward value := Sigma.ext rfl (heq_of_eq (swap_twice value.2))
  forward_backward value := Sigma.ext rfl (heq_of_eq (swap_twice value.2))
  forward_preserves := by intro _ _ _; rfl
  backward_preserves := by intro _ _ _; rfl

private def three : Section fibrantNat := ⟨⟨fun site => ⟨site, (3 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
private def leftName (localScope : Telescope terminal count) : SurfaceReading localScope := .ofDecorated (.given head three)
private def left : SurfaceAt root head := ⟨_, .convert head swapIso (leftName root).term, rfl⟩
private def selectedType := fibreType.reindex left.member.member
private def selectedForm : Derivation terminal selectedType := .pull tail left.member.member
private def six : Section selectedType :=
  ⟨⟨fun site => ⟨site, ⟨6, by change 6 < 8; decide⟩⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
private def rightName (localScope : Telescope terminal count) : SurfaceReading localScope := .ofDecorated (.given selectedForm six)
private def right : SurfaceAt root selectedForm := ⟨_, .convert selectedForm (eqIso rfl) (rightName root).term, rfl⟩

private def requirement : ConversionRequirement := ⟨⟨terminal, fibrantNat, fibrantNat, head, head⟩, swapIso⟩
private noncomputable def conversions : Conversions := ConversionRequirement.install (fun _ : Unit => requirement) registry

private noncomputable def host : Host where
  lexical := {
    conversions := conversions
    typeName {context} {_} _ label := by
      classical
      exact if equal : context = terminal then if label = 8 then some (equal.symm ▸ ⟨selectedType, selectedForm⟩) else none else none
    termName {context} {_} localScope label := by
      classical
      by_cases equal : context = terminal
      · subst context
        exact if label = 3 then some (leftName localScope) else if label = 6 then some (rightName localScope) else none
      · exact none
    pathHead _ := none
    pathBoundary _ := none
    glueBoundary _ := none
    kanBoundary _ _ := none }
  name _ _ := none
  meaning _ _ _ := none
  extension {_} {_} _ {_} {_} _ _ := none

private def isPullForm : {c : Presheaf.{0}} → {t : Small c} → Derivation c t → Bool
  | _, _, .pull _ _ => true
  | _, _, _ => false

private def isPull (key : ConversionKey) : Bool := isPullForm key.target

private theorem rightQuery : conversions.query (rightName root).formation selectedForm = some (eqIso rfl) := by
  let key : ConversionKey := ⟨terminal, selectedType, selectedType, selectedForm, selectedForm⟩
  have different (_ : Unit) : requirement.key ≠ key := by
    intro same
    have shapes := congrArg isPull same
    change false = true at shapes
    cases shapes
  have retains := ConversionRequirement.install_retains (fun _ : Unit => requirement) registry key different
  change conversions.query selectedForm selectedForm = registry.query selectedForm selectedForm at retains
  change conversions.query selectedForm selectedForm = some (eqIso (show selectedType = selectedType from rfl))
  rw [retains]
  classical
  change (if same : selectedType = selectedType then some (eqIso same) else none) = _
  rw [dite_eq_left rfl]

private def pair : PairPremises host head tail (.name (scope := root) (decls := declarations) 3) (.name 6) where
  firstReading := leftName root
  secondReading := rightName root
  left := left
  right := right
  firstAccepted := .name (by simp [host])
  leftSelected := (SurfaceReading.coerce_exact _ conversions head left).mpr ⟨swapIso,
    ConversionRequirement.install_satisfies _ _ (ConversionRequirement.singleton_coherent requirement) (), rfl⟩
  secondAccepted := .name (by simp [host])
  rightSelected := (SurfaceReading.coerce_exact _ conversions selectedForm right).mpr ⟨eqIso rfl, rightQuery, rfl⟩

private theorem selectedTypeName : Forms host root declarations (.name (kind := .formation) 8)
    ⟨⟨selectedType, selectedForm⟩, none⟩ := .typeName (by simp [host])

/-- A real registry changes the first section from three to seven, so
the second component uses Fin(8). The principal second projection and
an independently compiled re-ascription read the same section six in
that literal selected fibre. -/
theorem converted_left_selects_eight :
    (left.member.member.apply (d := 0) ()).2 = (7 : Nat) ∧ selectedType.family.fibre (d := 0) () = Fin 8 ∧
    ((right.member.member.apply (d := 0) ()).2).val = 6 ∧
    ∀ receiver,
      (compile host (.second (.pair head tail (.name (scope := root) (decls := declarations) 3) (.name 6)))).bind
        (ParameterSurface.infer receiver) = some ⟨selectedType, right.member, selectedForm⟩ ∧
      (compile host (.second (.pair head tail (.name (scope := root) (decls := declarations) 3) (.name 6)))).bind
        (ParameterSurface.infer receiver) = (compile host (.ascribeBuilt (.name 8) (.name 6) (decls := declarations))).bind
          (ParameterSurface.infer receiver) := by
  exact ⟨rfl, rfl, rfl, fun receiver => ⟨pair.second_compiler_reading receiver, pair.second_reascription selectedTypeName receiver⟩⟩

end ConvertedDomainExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
