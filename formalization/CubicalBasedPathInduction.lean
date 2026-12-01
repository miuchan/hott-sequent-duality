import CubicalPresheafLineEquivalence
import CubicalPresheafPathKan

namespace NatCubical.Glue.Sections.BasedIdentity

open BoundSides (CubeSub Dimension)

universe u v w x y z

/-- The fixed endpoint may be a section over any external presheaf. -/
structure PointedFamily (context : Presheaf.{v}) where
  total : Presheaf.{u}
  over : Map total context
  point : Map context total
  atPoint : ∀ {d} (parameter : context.At d), over.apply (point.apply parameter) = parameter

namespace PointedFamily

variable {context : Presheaf.{v}} (data : PointedFamily.{u,v} context)

/-- The variable endpoint is obtained by restricting the actual line at one.
    Only the zero endpoint is fixed. -/
structure Based (d : Nat) where
  parameter : context.At d
  path : data.total.At (d+1)
  along : data.over.apply path = context.restrict parameter CubeSub.weaken
  starts : data.total.restrict path (CubeSub.close false) = data.point.apply parameter

namespace Based

variable {data}

theorem equal {first next : data.Based d} (parameter : first.parameter = next.parameter)
    (path : first.path = next.path) : first = next := by
  cases first
  cases next
  cases parameter
  cases path
  rfl

def restrict (q : data.Based d) (sub : CubeSub d e) : data.Based e where
  parameter := context.restrict q.parameter sub
  path := data.total.restrict q.path sub.lift
  along := ((data.over.natural q.path sub.lift).symm.trans
    (congrArg (fun value => context.restrict value sub.lift) q.along)).trans
    (restrict_weaken_lift context q.parameter sub)
  starts := ((Box.end_restrict q.path sub false).symm.trans
    (congrArg (fun value => data.total.restrict value sub) q.starts)).trans
    (data.point.natural q.parameter sub)

/-- The endpoint to be eliminated over stays in the original family. -/
def endpoint (q : data.Based d) : data.total.At d :=
  data.total.restrict q.path (CubeSub.close true)

theorem endpoint_at (q : data.Based d) : data.over.apply q.endpoint = q.parameter := by
  unfold endpoint
  rw [← data.over.natural, q.along, restrict_weaken_close]

end Based

abbrev based : Presheaf.{max u v} where
  At := data.Based
  restrict := Based.restrict
  identity q := Based.equal (context.identity q.parameter) (by
    change data.total.restrict q.path CubeSub.identity.lift = q.path
    rw [cube_lift_identity, data.total.identity])
  compose q first next := Based.equal (context.compose q.parameter first next) (by
    change data.total.restrict (data.total.restrict q.path first.lift) next.lift =
      data.total.restrict q.path (first.thenDo next).lift
    rw [data.total.compose, CubeSub.lift_compose])
  congruent q := by
    intro first next same
    exact Based.equal (context.congruent q.parameter same) (data.total.congruent q.path same.lift)

def reflValue (parameter : context.At d) : data.Based d where
  parameter := parameter
  path := data.total.restrict (data.point.apply parameter) CubeSub.weaken
  along := (data.over.natural _ _).symm.trans (congrArg (fun value => context.restrict value CubeSub.weaken)
    (data.atPoint parameter))
  starts := restrict_weaken_close data.total _ false

def reflexivity : Map context data.based where
  apply := data.reflValue
  natural parameter sub := Based.equal rfl
    ((restrict_weaken_lift data.total (data.point.apply parameter) sub).trans
      (congrArg (fun value => data.total.restrict value CubeSub.weaken) (data.point.natural parameter sub)))

def endpointMap : Map data.based data.total where
  apply := Based.endpoint
  natural q sub := Box.end_restrict q.path sub true

private theorem erase_diagonal (d : Nat) :
    (CubeSub.weaken : CubeSub d (d+1)).thenDo (Connection.diagonal d) =
      (CubeSub.weaken : CubeSub d (d+1)).thenDo CubeSub.weaken := rfl

private theorem diagonal_start :
    CubeEquivalent ((Connection.diagonal d).thenDo (CubeSub.close false).lift)
      ((CubeSub.close false : CubeSub (d+1) d).thenDo CubeSub.weaken) := by
  intro name valuation
  refine Fin.cases ?_ (fun _ => rfl) name
  change (valuation (0, true) && false) = false
  exact Bool.and_false _

/-- Apply the connection to the path coordinate and the new contraction
    coordinate. Its restriction at contraction time one is the given path. -/
def contraction (q : data.Based d) : data.Based (d+1) where
  parameter := context.restrict q.parameter CubeSub.weaken
  path := data.total.restrict q.path (Connection.diagonal d)
  along := by
    rw [← data.over.natural, q.along, context.compose, erase_diagonal, ← context.compose]
  starts := by
    rw [data.total.compose]
    exact (data.total.congruent q.path Connection.diagonal_lower).trans
      ((data.total.compose q.path _ _).symm.trans
        ((congrArg (fun value => data.total.restrict value CubeSub.weaken) q.starts).trans
          (data.point.natural q.parameter CubeSub.weaken)))

theorem contraction_lower (q : data.Based d) :
    data.based.restrict (data.contraction q) (CubeSub.close false) = data.reflValue q.parameter := by
  refine Based.equal (restrict_weaken_close context q.parameter false) ?_
  change data.total.restrict (data.total.restrict q.path (Connection.diagonal d)) (CubeSub.close false).lift =
    data.total.restrict (data.point.apply q.parameter) CubeSub.weaken
  rw [data.total.compose]
  exact (data.total.congruent q.path diagonal_start).trans
    ((data.total.compose q.path _ _).symm.trans
      (congrArg (fun value => data.total.restrict value CubeSub.weaken) q.starts))

theorem contraction_upper (q : data.Based d) :
    data.based.restrict (data.contraction q) (CubeSub.close true) = q := by
  refine Based.equal (restrict_weaken_close context q.parameter true) ?_
  change data.total.restrict (data.total.restrict q.path (Connection.diagonal d)) (CubeSub.close true).lift = q.path
  rw [data.total.compose]
  exact (data.total.congruent q.path Connection.diagonal_close_lift_upper).trans (data.total.identity q.path)

theorem contraction_natural (q : data.Based d) (sub : CubeSub d e) :
    data.based.restrict (data.contraction q) sub.lift = data.contraction (data.based.restrict q sub) := by
  refine Based.equal (restrict_weaken_lift context q.parameter sub) ?_
  change data.total.restrict (data.total.restrict q.path (Connection.diagonal d)) sub.lift.lift =
    data.total.restrict (data.total.restrict q.path sub.lift) (Connection.diagonal e)
  rw [data.total.compose, data.total.compose, Connection.diagonal_lift]

theorem contraction_refl (parameter : context.At d) :
    data.contraction (data.reflValue parameter) =
      data.based.restrict (data.reflValue parameter) CubeSub.weaken := by
  refine Based.equal rfl ?_
  change data.total.restrict (data.total.restrict (data.point.apply parameter) CubeSub.weaken) (Connection.diagonal d) =
    data.total.restrict (data.total.restrict (data.point.apply parameter) CubeSub.weaken) CubeSub.weaken.lift
  rw [data.total.compose, data.total.compose, erase_diagonal, weaken_lift]

end PointedFamily

/-- A reflexivity method is a section over the actual reflexivity map.
    The motive uses its original chosen relative composition. -/
structure Motive {context : Presheaf.{v}} (data : PointedFamily.{u,v} context) where
  total : Presheaf.{w}
  over : Map total data.based
  kan : Kan Cofibrations.original over
  method : Map context total
  atMethod : ∀ {d} (parameter : context.At d), over.apply (method.apply parameter) = data.reflValue parameter

namespace Motive

variable {context : Presheaf.{v}} {data : PointedFamily.{u,v} context}
  (motive : Motive.{u,v,w} data)

def box (input : data.Based d) : Box motive.over d :=
  Box.emptyLine (data.contraction input) (motive.method.apply input.parameter)
    ((motive.atMethod input.parameter).trans (data.contraction_lower input).symm)

theorem box_pull (input : data.Based d) (sub : CubeSub d e) :
    (motive.box input).pull sub = motive.box (data.based.restrict input sub) := by
  apply Box.ext_components (left := (motive.box input).pull sub)
    (right := motive.box (data.based.restrict input sub))
  · exact data.contraction_natural input sub
  · exact Extent.formula_pull (.bottom : Dimension d) sub
  · exact motive.method.natural input.parameter sub
  · intro f next before after
    exact (Extent.empty_elim after).elim

/-- The actual chosen composition defines the value of bare path induction. -/
def eliminate (input : data.Based d) : motive.total.At d :=
  motive.kan.compose (motive.box input) (Extent.empty_allowed d)

theorem eliminate_at (input : data.Based d) : motive.over.apply (motive.eliminate input) = input :=
  (motive.kan.atUpper _ _).trans (data.contraction_upper input)

theorem eliminate_natural (input : data.Based d) (sub : CubeSub d e) :
    motive.total.restrict (motive.eliminate input) sub = motive.eliminate (data.based.restrict input sub) :=
  (motive.kan.natural _ _ sub).trans (motive.kan.compose_equal (motive.box_pull input sub) _ _)

def eliminateMap : Map data.based motive.total :=
  ⟨motive.eliminate, motive.eliminate_natural⟩

def filler (input : data.Based d) : motive.total.At (d+1) :=
  motive.kan.cchmFilling.fill (motive.box input) (Extent.empty_allowed d)

theorem filler_at (input : data.Based d) : motive.over.apply (motive.filler input) = data.contraction input :=
  motive.kan.cchmFilling.atParameter _ _

theorem filler_natural (input : data.Based d) (sub : CubeSub d e) :
    motive.total.restrict (motive.filler input) sub.lift = motive.filler (data.based.restrict input sub) :=
  (motive.kan.cchmFilling.natural _ _ sub).trans
    (motive.kan.cchmFilling.fill_equal (motive.box_pull input sub) _ _)

/-- Reversing the chosen filler at reflexivity produces the propositional
    beta from elimination back to the given method. -/
def beta (parameter : context.At d) : motive.total.At (d+1) :=
  motive.total.restrict (motive.filler (data.reflValue parameter)) (reverseLineSub d)

theorem beta_at (parameter : context.At d) :
    motive.over.apply (motive.beta parameter) =
      data.based.restrict (data.reflValue parameter) CubeSub.weaken := by
  unfold beta
  refine (motive.over.natural _ _).symm.trans ?_
  refine congrArg (fun value => data.based.restrict value (reverseLineSub d))
    ((motive.filler_at _).trans (data.contraction_refl parameter)) |>.trans ?_
  exact (data.based.compose (data.reflexivity.apply parameter) CubeSub.weaken (reverseLineSub d)).trans
    (congrArg (data.based.restrict (data.reflexivity.apply parameter)) (reverseLine_weaken d))

theorem beta_lower (parameter : context.At d) :
    motive.total.restrict (motive.beta parameter) (CubeSub.close false) =
      motive.eliminate (data.reflValue parameter) :=
  (restrict_reverseLine_close motive.total _ false).trans (motive.kan.cchmFilling.upper _ _)

theorem beta_upper (parameter : context.At d) :
    motive.total.restrict (motive.beta parameter) (CubeSub.close true) = motive.method.apply parameter :=
  (restrict_reverseLine_close motive.total _ true).trans (motive.kan.cchmFilling.lower _ _)

theorem beta_natural (parameter : context.At d) (sub : CubeSub d e) :
    motive.total.restrict (motive.beta parameter) sub.lift =
      motive.beta (context.restrict parameter sub) := by
  unfold beta
  rw [restrict_reverseLine_lift, motive.filler_natural]
  exact congrArg (fun q => motive.total.restrict (motive.filler q) (reverseLineSub e))
    (data.reflexivity.natural parameter sub)

def betaLine : PathLine context motive.over where
  line parameter := data.based.restrict (data.reflValue parameter) CubeSub.weaken
  natural parameter sub :=
    (restrict_weaken_lift data.based (data.reflValue parameter) sub).trans
      (congrArg (fun input => data.based.restrict input CubeSub.weaken) (data.reflexivity.natural parameter sub))
  endpoint
    | false => data.reflexivity.thenMap motive.eliminateMap
    | true => motive.method
  endpoint_at := by
    intro d side parameter
    change _ = data.based.restrict (data.based.restrict (data.reflValue parameter) CubeSub.weaken) (CubeSub.close side)
    rw [restrict_weaken_close]
    cases side
    · exact motive.eliminate_at (data.reflValue parameter)
    · exact motive.atMethod parameter

def betaMember (parameter : context.At d) : motive.betaLine.Member parameter where
  value := motive.beta parameter
  atLine := motive.beta_at parameter
  endpoint
    | false => motive.beta_lower parameter
    | true => motive.beta_upper parameter

theorem betaMember_natural (parameter : context.At d) (sub : CubeSub d e) :
    (motive.betaMember parameter).restrict sub = motive.betaMember (context.restrict parameter sub) :=
  eq_of_heq (PathLine.Member.heq_value rfl (motive.beta_natural parameter sub))

end Motive

section ContextChange

variable {context : Presheaf.{v}} {newContext : Presheaf.{y}}
  {old : PointedFamily.{u,v} context} {new : PointedFamily.{x,y} newContext}
  {change : Map newContext context}

/-- A context map preserving the chosen initial endpoint. -/
structure PointedMap (new : PointedFamily.{x,y} newContext) (old : PointedFamily.{u,v} context)
    (change : Map newContext context) where
  values : FamilyMap new.over old.over change
  point : ∀ {d} (parameter : newContext.At d),
    values.value.apply (new.point.apply parameter) = old.point.apply (change.apply parameter)

namespace PointedMap

variable (map : PointedMap new old change)

def basedMap : Map new.based old.based where
  apply input :=
    { parameter := change.apply input.parameter
      path := map.values.value.apply input.path
      along := (map.values.over input.path).trans
        ((congrArg change.apply input.along).trans (change.natural input.parameter CubeSub.weaken).symm)
      starts := (map.values.value.natural input.path (CubeSub.close false)).trans
        ((congrArg map.values.value.apply input.starts).trans (map.point input.parameter)) }
  natural input sub := PointedFamily.Based.equal (change.natural input.parameter sub)
    (map.values.value.natural input.path sub.lift)

theorem refl (parameter : newContext.At d) :
    map.basedMap.apply (new.reflValue parameter) = old.reflValue (change.apply parameter) :=
  PointedFamily.Based.equal rfl
    ((map.values.value.natural _ CubeSub.weaken).symm.trans
      (congrArg (fun value => old.total.restrict value CubeSub.weaken) (map.point parameter)))

theorem contraction (input : new.Based d) :
    map.basedMap.apply (new.contraction input) = old.contraction (map.basedMap.apply input) :=
  PointedFamily.Based.equal (change.natural input.parameter CubeSub.weaken).symm
    (map.values.value.natural input.path (Connection.diagonal d)).symm

end PointedMap

namespace PointedFamily

def reindex (old : PointedFamily.{u,v} context) (change : Map newContext context) : PointedFamily.{max u y,y} newContext where
  total := old.over.pullback change
  over := old.over.pullbackProjection change
  point :=
    { apply parameter := ⟨(parameter, old.point.apply (change.apply parameter)), old.atPoint _⟩
      natural parameter sub := Subtype.ext (Prod.ext rfl
        ((old.point.natural (change.apply parameter) sub).trans
          (congrArg old.point.apply (change.natural parameter sub)))) }
  atPoint _ := rfl

def reindexMap (old : PointedFamily.{u,v} context) (change : Map newContext context) :
    PointedMap (old.reindex change) old change :=
  ⟨old.over.pullbackFamilyMap change, fun _ => rfl⟩

end PointedFamily

structure MotiveMap (baseMap : PointedMap new old change) (newMotive : Motive.{x,y,z} new) (oldMotive : Motive.{u,v,w} old) where
  values : FamilyMap newMotive.over oldMotive.over baseMap.basedMap
  preserves : values.Preserves newMotive.kan oldMotive.kan
  method : ∀ {d} (parameter : newContext.At d),
    values.value.apply (newMotive.method.apply parameter) = oldMotive.method.apply (change.apply parameter)

namespace MotiveMap

variable {oldMotive : Motive.{u,v,w} old} {newMotive : Motive.{x,y,z} new}
  {baseMap : PointedMap new old change} (map : MotiveMap baseMap newMotive oldMotive)

theorem box (input : new.Based d) :
    map.values.mapBox (newMotive.box input) = oldMotive.box (baseMap.basedMap.apply input) := by
  apply Box.ext_components (left := map.values.mapBox (newMotive.box input))
    (right := oldMotive.box (baseMap.basedMap.apply input)) (baseMap.contraction input) rfl (map.method input.parameter)
  intro e sub before after
  exact (Extent.empty_elim after).elim

theorem eliminate (input : new.Based d) :
    map.values.value.apply (newMotive.eliminate input) = oldMotive.eliminate (baseMap.basedMap.apply input) :=
  (map.preserves (newMotive.box input) _).trans (oldMotive.kan.compose_equal (map.box input) _ _)

theorem filler (input : new.Based d) :
    map.values.value.apply (newMotive.filler input) = oldMotive.filler (baseMap.basedMap.apply input) :=
  (FamilyMap.Preserves.filling map.values map.preserves (fun _ => ⟨.literal 0 false, rfl⟩) (newMotive.box input) _).trans
    (oldMotive.kan.cchmFilling.fill_equal (map.box input) _ _)

theorem beta (parameter : newContext.At d) :
    map.values.value.apply (newMotive.beta parameter) = oldMotive.beta (change.apply parameter) := by
  unfold Motive.beta
  refine (map.values.value.natural _ _).symm.trans ?_
  exact congrArg (fun line => oldMotive.total.restrict line (reverseLineSub d))
    ((map.filler _).trans (congrArg oldMotive.filler (baseMap.refl parameter)))

end MotiveMap

namespace Motive

variable (motive : Motive.{u,v,w} old) (change : Map newContext context)

/-- Pull back both the pointed family and the chosen Kan motive along an
    arbitrary contextual substitution. -/
def reindex : Motive.{max u y,y,max w (max u y)} (old.reindex change) where
  total := motive.over.pullback (old.reindexMap change).basedMap
  over := motive.over.pullbackProjection (old.reindexMap change).basedMap
  kan := (motive.over.pullbackLift (old.reindexMap change).basedMap).liftKan motive.kan
  method :=
    { apply parameter := ⟨((old.reindex change).reflValue parameter, motive.method.apply (change.apply parameter)),
        (motive.atMethod _).trans ((old.reindexMap change).refl parameter).symm⟩
      natural parameter sub := Subtype.ext (Prod.ext ((old.reindex change).reflexivity.natural parameter sub)
        ((motive.method.natural (change.apply parameter) sub).trans
          (congrArg motive.method.apply (change.natural parameter sub)))) }
  atMethod _ := rfl

def reindexMap : MotiveMap (old.reindexMap change) (motive.reindex change) motive :=
  ⟨motive.over.pullbackFamilyMap (old.reindexMap change).basedMap,
    (motive.over.pullbackLift (old.reindexMap change).basedMap).liftKan_preserves motive.kan,
    fun _ => rfl⟩

theorem eliminate_reindex (input : (old.reindex change).Based d) :
    (motive.reindexMap change).values.value.apply ((motive.reindex change).eliminate input) =
      motive.eliminate ((old.reindexMap change).basedMap.apply input) :=
  (motive.reindexMap change).eliminate input

theorem beta_reindex (parameter : newContext.At d) :
    (motive.reindexMap change).values.value.apply ((motive.reindex change).beta parameter) =
      motive.beta (change.apply parameter) :=
  (motive.reindexMap change).beta parameter

end Motive

end ContextChange

end NatCubical.Glue.Sections.BasedIdentity
