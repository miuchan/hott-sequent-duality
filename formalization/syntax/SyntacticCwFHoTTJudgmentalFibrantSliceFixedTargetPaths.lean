import SyntacticCwFHoTTJudgmentalFibrantSlice

namespace SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice.FixedTargetPaths

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Pullback)

variable {B : TelescopeContext} {X Y Z Q : Object B}
private abbrev D := Judgmental.category
local infixr:70 " ≫ " => Judgmental.comp
local infixr:70 " ≫ₛ " => Arrow.thenMap

private theorem through {U V W L : TelescopeContext} (a : Judgmental.Arrow U V)
    {b : Judgmental.Arrow V W} {c : Judgmental.Arrow W L} {d : Judgmental.Arrow V L}
    (reads : b ≫ c = d) : (a ≫ b) ≫ c = a ≫ d :=
  (D.assoc _ _ _).trans (congrArg (a ≫ ·) reads)

private theorem fromPrefix {U V W L : TelescopeContext} {a : Judgmental.Arrow U V}
    {b : Judgmental.Arrow V W} (c : Judgmental.Arrow W L) {d : Judgmental.Arrow U W}
    (reads : a ≫ b = d) : a ≫ b ≫ c = d ≫ c :=
  (D.assoc _ _ _).symm.trans (congrArg (· ≫ c) reads)

private theorem pullback_ext {U V W R : TelescopeContext} {a : Judgmental.Arrow U W} {b : Judgmental.Arrow V W}
    (p : Pullback (D := D) a b) {first next : Judgmental.Arrow R p.apex}
    (left : first ≫ p.left = next ≫ p.left) (right : first ≫ p.right = next ≫ p.right) :
    first = next := by
  have agrees : (next ≫ p.left) ≫ a = (next ≫ p.right) ≫ b :=
    (through next p.square).trans (D.assoc _ _ _).symm
  exact (p.unique _ _ agrees first left right).trans (p.unique _ _ agrees next rfl rfl).symm

private noncomputable def path (f : Arrow X Q) : SourceMappingPath f.value :=
  sourceMappingPath f.value

private theorem named {first : Arrow X Q} {next : Arrow Y Q} (move : Arrow X Y)
    (commutes : move ≫ₛ next = first) :
    ((path first).square.left ≫ move.value) ≫ next.value =
      (path first).square.right ≫ (contextualPath Q.total).source :=
  (through (path first).square.left (congrArg Arrow.value commutes)).trans (path first).square.square

private noncomputable def movedValue {first : Arrow X Q} {next : Arrow Y Q} (move : Arrow X Y)
    (commutes : move ≫ₛ next = first) :
    Judgmental.Arrow (factor first).middle.total (factor next).middle.total :=
  (path next).square.lift ((path first).square.left ≫ move.value) (path first).square.right (named move commutes)

theorem reads_source {first : Arrow X Q} {next : Arrow Y Q} (move : Arrow X Y)
    (commutes : move ≫ₛ next = first) :
    movedValue move commutes ≫ (path next).square.left = (path first).square.left ≫ move.value :=
  (path next).square.lift_left _ _ (named move commutes)

theorem reads_path {first : Arrow X Q} {next : Arrow Y Q} (move : Arrow X Y)
    (commutes : move ≫ₛ next = first) :
    movedValue move commutes ≫ (path next).square.right = (path first).square.right :=
  (path next).square.lift_right _ _ (named move commutes)

private theorem movedEndpoint {first : Arrow X Q} {next : Arrow Y Q} (move : Arrow X Y)
    (commutes : move ≫ₛ next = first) :
    movedValue move commutes ≫ (factor next).endpoint.value = (factor first).endpoint.value :=
  fromPrefix (contextualPath Q.total).target (reads_path move commutes)

/-- Functoriality of the actual slice factorization on squares with a
    held target. The movement is the unique simultaneous lift of the
    original domain map and identical whole target path. -/
noncomputable def map {first : Arrow X Q} {next : Arrow Y Q} (move : Arrow X Y)
    (commutes : move ≫ₛ next = first) :
    Arrow (factor first).middle (factor next).middle :=
  ⟨movedValue move commutes, fromPrefix Q.projection (movedEndpoint move commutes)⟩

theorem map_endpoint {first : Arrow X Q} {next : Arrow Y Q} (move : Arrow X Y)
    (commutes : move ≫ₛ next = first) :
    map move commutes ≫ₛ (factor next).endpoint = (factor first).endpoint :=
  Arrow.ext (movedEndpoint move commutes)

theorem map_id (first : Arrow X Q) :
    map (Arrow.identity X) ((category B).id_then first) = Arrow.identity (factor first).middle := by
  apply Arrow.ext
  apply pullback_ext (path first).square
  · exact (reads_source (Arrow.identity X) ((category B).id_then first)).trans ((D.then_id _).trans (D.id_then _).symm)
  · exact (reads_path (Arrow.identity X) ((category B).id_then first)).trans (D.id_then _).symm

theorem map_comp {first : Arrow X Q} {next : Arrow Y Q} {last : Arrow Z Q}
    (a : Arrow X Y) (b : Arrow Y Z) (firstRead : a ≫ₛ next = first) (nextRead : b ≫ₛ last = next) :
    map (a ≫ₛ b) (((category B).assoc _ _ _).trans ((congrArg (a ≫ₛ ·) nextRead).trans firstRead)) =
      map a firstRead ≫ₛ map b nextRead := by
  apply Arrow.ext
  have commutes : (a ≫ₛ b) ≫ₛ last = first := ((category B).assoc _ _ _).trans
    ((congrArg (a ≫ₛ ·) nextRead).trans firstRead)
  apply pullback_ext (path last).square
  · have composite : (movedValue a firstRead ≫ movedValue b nextRead) ≫ (path last).square.left =
        (path first).square.left ≫ a.value ≫ b.value :=
      (through (movedValue a firstRead) (reads_source b nextRead)).trans
        ((fromPrefix b.value (reads_source a firstRead)).trans (D.assoc _ _ _))
    exact (reads_source (a ≫ₛ b) commutes).trans composite.symm
  · have composite : (movedValue a firstRead ≫ movedValue b nextRead) ≫ (path last).square.right =
        (path first).square.right :=
      (through (movedValue a firstRead) (reads_path b nextRead)).trans (reads_path a firstRead)
    exact (reads_path (a ≫ₛ b) commutes).trans composite.symm

/-- The exact graph refinement is natural, including the original
    whole reflexivity path at the named result. -/
theorem incoming_natural {first : Arrow X Q} {next : Arrow Y Q} (move : Arrow X Y)
    (commutes : move ≫ₛ next = first) :
    move ≫ₛ (factor next).incoming = (factor first).incoming ≫ₛ map move commutes := by
  apply Arrow.ext
  apply pullback_ext (path next).square
  · have a : (move.value ≫ (path next).incoming) ≫ (path next).square.left = move.value :=
      (through move.value (path next).incoming_source).trans (D.then_id _)
    have b : ((path first).incoming ≫ movedValue move commutes) ≫ (path next).square.left = move.value :=
      (through (path first).incoming (reads_source move commutes)).trans
        ((fromPrefix move.value (path first).incoming_source).trans (D.id_then _))
    exact a.trans b.symm
  · have a : (move.value ≫ (path next).incoming) ≫ (path next).square.right =
        first.value ≫ (contextualPath Q.total).refl :=
      (through move.value (path next).incoming_path).trans
        (fromPrefix (contextualPath Q.total).refl (congrArg Arrow.value commutes))
    have b : ((path first).incoming ≫ movedValue move commutes) ≫ (path next).square.right =
        first.value ≫ (contextualPath Q.total).refl :=
      (through (path first).incoming (reads_path move commutes)).trans (path first).incoming_path
    exact a.trans b.symm

end SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice.FixedTargetPaths
