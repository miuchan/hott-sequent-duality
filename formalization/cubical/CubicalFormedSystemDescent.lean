import CubicalRussellCompositionPull

namespace NatCubical.Glue.Sections.FormedSystemDescent

universe u w z

/-- Original written tests cover every generalized point, including
each whole parameter cube of a Kan box. -/
structure Cover (base : Presheaf.{w}) (width : Nat) where
  face : Fin width → Face base
  test : ∀ i, (face i).Test
  covers : ∀ {d} (point : base.At d), ∃ i, (face i).holds point

def projection {base : Presheaf.{w}} (face : Face base) : Map face.context base :=
  ⟨Subtype.val, fun _ _ => rfl⟩

def intersection {base : Presheaf.{w}} (first next : Face base) : Face base where
  holds point := first.holds point ∧ next.holds point
  stable active sub := ⟨first.stable active.1 sub, next.stable active.2 sub⟩

def inclusion {base : Presheaf.{w}} (common face : Face base)
    (among : ∀ {d} {point : base.At d}, common.holds point → face.holds point) :
    Map common.context face.context :=
  ⟨fun point => ⟨point.val, among point.property⟩, fun _ _ => Subtype.ext rfl⟩

variable {base : Presheaf.{w}} {width : Nat} (cover : Cover base width)

def first (i j : Fin width) : Map (intersection (cover.face i) (cover.face j)).context (cover.face i).context :=
  inclusion _ _ fun both => both.1

def next (i j : Fin width) : Map (intersection (cover.face i) (cover.face j)).context (cover.face j).context :=
  inclusion _ _ fun both => both.2

/-- A finite type system uses actual fibrant families, including
the specified Kan operations, and comparison on their exact common
scopes. The fibre universe can be chosen arbitrarily. -/
structure System (cover : Cover base width) where
  branch : ∀ i, Fibrant.{w,u} (cover.face i).context
  overlap : ∀ i j, (branch i).reindex (first cover i j) = (branch j).reindex (next cover i j)

variable {cover} (system : System.{u,w} cover)

theorem classify_reindex {old : Presheaf.{w}} {new : Presheaf.{z}}
    (type : Fibrant.{w,u} old) (change : Map new old) :
    (type.reindex change).classify = change.thenMap type.classify := by
  have same : Russell.decodeFibrant (change.thenMap type.classify) = type.reindex change :=
    (Russell.decodeFibrant_reindex type.classify change).symm.trans
      (congrArg (fun T => T.reindex change) (Russell.decodeFibrant_classify type))
  exact (congrArg Fibrant.classify same).symm.trans (Russell.classify_decodeFibrant _)

private theorem reads_overlap (i j : Fin width) {d : Nat} (point : base.At d)
    (left : (cover.face i).holds point) (right : (cover.face j).holds point) :
    (system.branch i).classify.apply ⟨point, left⟩ = (system.branch j).classify.apply ⟨point, right⟩ := by
  have same := (classify_reindex (system.branch i) (first cover i j)).symm.trans
    ((congrArg Fibrant.classify (system.overlap i j)).trans
      (classify_reindex (system.branch j) (next cover i j)))
  exact congrArg (fun map => map.apply ⟨point, left, right⟩) same

/-- Search the original written tests, in their given order. -/
def select (cover : Cover base width) (point : base.At d) : {i : Fin width // (cover.face i).holds point} :=
  let active (i : Fin width) := (cover.test i).exposed point
  match found : (List.finRange width).find? active with
  | some i => ⟨i, ((cover.test i).exposed_iff point).mp (List.find?_some (p := active) found)⟩
  | none => False.elim (by
      obtain ⟨i, here⟩ := cover.covers point
      exact (List.find?_eq_none.mp found i (List.mem_finRange i)) (((cover.test i).exposed_iff point).mpr here))

private def value (point : base.At d) : RussellCode.{u} d :=
  let i := select cover point
  (system.branch i.val).classify.apply ⟨point, i.property⟩

/-- The assembly uses the metatheoretic classifier of fibrant
families in the next universe. No small code in the object language
is required. -/
def assembleCodes : Map base russellUniverse.{u} where
  apply := value system
  natural point sub := by
    let i := select cover point
    let j := select cover (base.restrict point sub)
    exact ((system.branch i.val).classify.natural ⟨point, i.property⟩ sub).trans
      (reads_overlap system i.val j.val _ ((cover.face i.val).stable i.property sub) j.property)

def assemble : Fibrant.{w,u} base := Russell.decodeFibrant (assembleCodes system)

theorem branch_code (i : Fin width) :
    (projection (cover.face i)).thenMap (assembleCodes system) = (system.branch i).classify := by
  apply Map.equal_of_apply_eq
  intro d point
  let j := select cover point.val
  exact reads_overlap system j.val i point.val j.property point.property

/-- Restriction returns the very same fibrant record of a branch,
including its chosen composition. -/
theorem branch_read (i : Fin width) :
    (assemble system).reindex (projection (cover.face i)) = system.branch i :=
  (Russell.decodeFibrant_reindex _ _).trans
    ((congrArg Russell.decodeFibrant (branch_code system i)).trans (Russell.decodeFibrant_classify _))

theorem unique (candidate : Fibrant.{w,u} base)
    (reads : ∀ i, candidate.reindex (projection (cover.face i)) = system.branch i) :
    candidate = assemble system := by
  have same : candidate.classify = assembleCodes system := by
    apply Map.equal_of_apply_eq
    intro d point
    let i := select cover point
    have localRead := (classify_reindex candidate (projection (cover.face i.val))).symm.trans
      (congrArg Fibrant.classify (reads i.val))
    exact congrArg (fun map => map.apply ⟨point, i.property⟩) localRead
  exact (Russell.decodeFibrant_classify candidate).symm.trans (congrArg Russell.decodeFibrant same)

section Pull

variable {new : Presheaf.{z}} (change : Map new base)

def Cover.pull (cover : Cover base width) : Cover new width where
  face i := (cover.face i).pull change
  test i := ⟨fun point => (cover.test i).exposed (change.apply point),
    fun point => (cover.test i).exposed_iff (change.apply point)⟩
  covers point := cover.covers (change.apply point)

private theorem first_pull (i j : Fin width) :
    (first (cover.pull change) i j).thenMap ((cover.face i).contextMap change) =
      ((intersection (cover.face i) (cover.face j)).contextMap change).thenMap (first cover i j) :=
  Map.equal_of_apply_eq (fun _ => Subtype.ext rfl)

private theorem next_pull (i j : Fin width) :
    (next (cover.pull change) i j).thenMap ((cover.face j).contextMap change) =
      ((intersection (cover.face i) (cover.face j)).contextMap change).thenMap (next cover i j) :=
  Map.equal_of_apply_eq (fun _ => Subtype.ext rfl)

def pull : System.{u,z} (cover.pull change) where
  branch i := (system.branch i).reindex ((cover.face i).contextMap change)
  overlap i j := by
    let left := (cover.face i).contextMap change
    let right := (cover.face j).contextMap change
    let both := (intersection (cover.face i) (cover.face j)).contextMap change
    have leftRead := ((system.branch i).reindex_compose left (first (cover.pull change) i j)).trans
      ((congrArg (system.branch i).reindex (first_pull change i j)).trans
        ((system.branch i).reindex_compose (first cover i j) both).symm)
    have rightRead := ((system.branch j).reindex_compose right (next (cover.pull change) i j)).trans
      ((congrArg (system.branch j).reindex (next_pull change i j)).trans
        ((system.branch j).reindex_compose (next cover i j) both).symm)
    exact leftRead.trans ((congrArg (fun type => type.reindex both) (system.overlap i j)).trans rightRead.symm)

/-- The moved cover is reassembled from its own branch families and
tests. This agrees with the original complete chosen Kan family
after arbitrary base change. -/
theorem assemble_pull : assemble (pull system change) = (assemble system).reindex change := by
  symm
  apply unique (pull system change)
  intro i
  let old := projection (cover.face i)
  let new := projection ((cover.pull change).face i)
  let leg := (cover.face i).contextMap change
  have squares : new.thenMap change = leg.thenMap old := Map.equal_of_apply_eq (fun _ => rfl)
  exact (((assemble system).reindex_compose change new).trans
    ((congrArg (assemble system).reindex squares).trans ((assemble system).reindex_compose old leg).symm)).trans
    (congrArg (fun type => type.reindex leg) (branch_read system i))

end Pull
end NatCubical.Glue.Sections.FormedSystemDescent
