import CubicalStrictSmallDisplayedPaths
import CubicalRussellNormalizedPull
import CubicalPresheafPathBaseChangeCoherence

namespace NatCubical.Glue.Sections.StrictSmallDisplayedPaths

open BoundSides (CubeSub)

universe u v w x y

section Presentation

variable {context : Presheaf.{v}} {base : Presheaf.{w}}
  (family : Fibrant.{v,u} context) (line : PathLine base family.family.projection)

/-- The compact subtype inherits the chosen Kan composition of the
complete ambient path via its two strictly inverse encodings. -/
def presentation : FamilyMap.Presentation line.displayed.projection (displayed family.family line).projection where
  encode := ⟨encodeMap family.family line, fun _ => rfl⟩
  decode := ⟨decodeMap family.family line, fun _ => rfl⟩
  decode_encode member := Sigma.ext rfl (heq_of_eq (Member.decode_encode member.2))
  encode_decode member := Sigma.ext rfl (heq_of_eq (Member.encode_decode member.2))

def fibrant : Fibrant.{w,u} base :=
  ⟨displayed family.family line, (presentation family line).kan (line.kan family.kan)⟩

def code : Map base russellUniverse.{u} := (fibrant family line).classify

theorem decode_code : Russell.decodeFibrant (code family line) = fibrant family line :=
  Russell.decodeFibrant_classify _

theorem encode_preserves :
    (presentation family line).encode.Preserves (fibrant family line).kan (line.kan family.kan) :=
  (presentation family line).encode_preserves (line.kan family.kan)

theorem decode_preserves :
    (presentation family line).decode.Preserves (line.kan family.kan) (fibrant family line).kan :=
  (presentation family line).decode_preserves (line.kan family.kan)

def pathIso : FibrantIso (fibrant family line) (line.fibrant family.kan) where
  forward := (presentation family line).encode
  backward := (presentation family line).decode
  backward_forward := (presentation family line).decode_encode
  forward_backward := (presentation family line).encode_decode
  forward_preserves := encode_preserves family line
  backward_preserves := decode_preserves family line

theorem compose_encoding {d : Nat} (box : Box (fibrant family line).family.projection d)
    (allowed : Cofibrations.original.allows box.extent) :
    (encodeMap family.family line).apply ((fibrant family line).kan.compose box allowed) =
      (line.kan family.kan).compose ((presentation family line).encode.mapBox box) allowed :=
  encode_preserves family line box allowed

theorem fill_encoding {d : Nat} (box : Box (fibrant family line).family.projection d)
    (allowed : Cofibrations.original.allows box.extent) :
    (encodeMap family.family line).apply ((fibrant family line).kan.cchmFilling.fill box allowed) =
      (line.kan family.kan).cchmFilling.fill ((presentation family line).encode.mapBox box) allowed :=
  FamilyMap.Preserves.filling (presentation family line).encode (encode_preserves family line)
    (fun _ => ⟨.literal 0 false, rfl⟩) box allowed

end Presentation

theorem classify_change {base : Presheaf.{w}} {other : Presheaf.{x}} (family : Fibrant.{w,u} base)
    (change : Map other base) : (family.reindex change).classify = change.thenMap family.classify := by
  apply Map.equal_of_apply_eq
  intro d parameter
  exact (family.reindex_compose change (nameMap parameter)).trans
    (congrArg family.reindex (nameMap_natural change parameter))

section LinePull

variable {context : Presheaf.{v}} {base : Presheaf.{w}}
  {newContext : Presheaf.{x}} {newBase : Presheaf.{y}}
  (family : Fibrant.{v,u} context) (line : PathLine base family.family.projection)
  (newFamily : Fibrant.{x,u} newContext)
  (baseChange : Map newBase base) (contextChange : Map newContext context)
  (shape : PathLine.LinePull line baseChange contextChange)
  (ambient : FamilyMap newFamily.family.projection family.family.projection contextChange)
  (lift : ambient.Lift)

/-- The compact representations carry precisely the same chosen Kan
operation after pullback when their fibres and encoded whole cubes
agree. The ambient preserving map controls the original composition. -/
theorem reindex_fibrant_of_encoding
    (preserves : ambient.Preserves newFamily.kan family.kan)
    (fibres : ∀ {d} (parameter : newBase.At d),
      Member family.family line (baseChange.apply parameter) = Member newFamily.family (shape.path ambient lift) parameter)
    (values : ∀ {d} (parameter : newBase.At d)
      (old : Member family.family line (baseChange.apply parameter))
      (next : Member newFamily.family (shape.path ambient lift) parameter),
      HEq old next → (Member.encode old).value = ambient.value.apply (Member.encode next).value) :
    (fibrant family line).reindex baseChange = fibrant newFamily (shape.path ambient lift) := by
  let pulled := shape.path ambient lift
  apply Fibrant.reindex_equal_of_presentations baseChange (displayed family.family line) (displayed newFamily.family pulled)
    (presentation family line) (presentation newFamily pulled)
    (line.kan family.kan) (pulled.kan newFamily.kan) (shape.pathMap ambient lift)
    (shape.pathMap_preserves ambient lift preserves) fibres
  intro d parameter old next members
  exact Sigma.ext rfl (PathLine.Member.heq_value rfl (values parameter old next members))

end LinePull

section AmbientReindex

variable {context : Presheaf.{v}} {base : Presheaf.{w}}
  {newContext : Presheaf.{x}} {newBase : Presheaf.{y}}
  (family : Fibrant.{v,u} context) (line : PathLine base family.family.projection)
  (baseChange : Map newBase base) (contextChange : Map newContext context)
  (shape : PathLine.LinePull line baseChange contextChange)

abbrev pulledLine := shape.path (family.family.reindexFamilyMap contextChange) (family.family.reindexLift contextChange)

private theorem compatible :
    Comparison family.family line (family.family.reindex contextChange)
      (pulledLine family line baseChange contextChange shape) baseChange :=
  Comparison.ofLinePull contextChange shape

/-- Canonical change of the ambient display and path parameters
preserves the small path by equality, including its chosen Kan. -/
theorem reindex_fibrant :
    (fibrant family line).reindex baseChange =
      fibrant (family.reindex contextChange) (pulledLine family line baseChange contextChange shape) := by
  let related := compatible family line baseChange contextChange shape
  refine reindex_fibrant_of_encoding family line (family.reindex contextChange) baseChange contextChange shape
    (family.family.reindexFamilyMap contextChange) (family.family.reindexLift contextChange)
    (family.reindex_preserves contextChange) related.fibre_eq ?_
  intro d parameter old next same
  exact Sigma.ext (shape.over parameter).symm (related.values parameter same)

/-- The strict equality compares the actual Russell names, including
their chosen operations at every representable neighbourhood. -/
theorem reindex_code :
    code (family.reindex contextChange) (pulledLine family line baseChange contextChange shape) =
      baseChange.thenMap (code family line) :=
  (congrArg Fibrant.classify (reindex_fibrant family line baseChange contextChange shape)).symm.trans
    (classify_change (fibrant family line) baseChange)

def reindexProjection :
    FamilyMap (fibrant (family.reindex contextChange) (pulledLine family line baseChange contextChange shape)).family.projection
      (fibrant family line).family.projection baseChange :=
  (fibrant family line).family.realizedMap baseChange
    (congrArg Fibrant.family (reindex_fibrant family line baseChange contextChange shape))

def reindexLift : (reindexProjection family line baseChange contextChange shape).Lift :=
  (fibrant family line).family.realizedLift baseChange
    (congrArg Fibrant.family (reindex_fibrant family line baseChange contextChange shape))

private theorem cast_member_heq {A B : Type u} (same : A = B) (member : A) : HEq (cast same member) member := by
  cases same
  rfl

/-- The projection determined by literal equality of compact displays
agrees with the ambient projection on every whole encoded path. -/
theorem reindex_path_encoding {d : Nat}
    (value : (fibrant (family.reindex contextChange) (pulledLine family line baseChange contextChange shape)).family.total.At d) :
    (encodeMap family.family line).apply ((reindexProjection family line baseChange contextChange shape).value.apply value) =
      (shape.pathMap (family.family.reindexFamilyMap contextChange) (family.family.reindexLift contextChange)).value.apply
        ((encodeMap (family.family.reindex contextChange) (pulledLine family line baseChange contextChange shape)).apply value) := by
  let related := compatible family line baseChange contextChange shape
  let old := cast (related.fibre_eq value.1).symm value.2
  let project := reindexProjection family line baseChange contextChange shape
  let oldDisplay := (fibrant family line).family
  have hvalue : HEq (project.value.apply value).2 value.2 :=
    oldDisplay.realizedMap_value baseChange
      (congrArg Fibrant.family (reindex_fibrant family line baseChange contextChange shape)) value
  have repaired : project.value.apply value = ⟨baseChange.apply value.1, old⟩ :=
    Sigma.ext (project.over value) (hvalue.trans (cast_member_heq (related.fibre_eq value.1).symm value.2).symm)
  have full : (Member.encode old).value = (family.family.reindexFamilyMap contextChange).value.apply (Member.encode value.2).value :=
    Sigma.ext (shape.over value.1).symm (related.values value.1 (cast_member_heq (related.fibre_eq value.1).symm value.2))
  exact (congrArg (encodeMap family.family line).apply repaired).trans
    (Sigma.ext rfl (PathLine.Member.heq_value rfl full))

theorem reindex_lift_encoding {d : Nat} (parameter : newBase.At d)
    (value : (fibrant family line).family.total.At d)
    (over : (fibrant family line).family.projection.apply value = baseChange.apply parameter) :
    (shape.pathMap (family.family.reindexFamilyMap contextChange) (family.family.reindexLift contextChange)).value.apply
        ((encodeMap (family.family.reindex contextChange) (pulledLine family line baseChange contextChange shape)).apply
          ((reindexLift family line baseChange contextChange shape).lift parameter value over)) =
      (encodeMap family.family line).apply value :=
  (reindex_path_encoding family line baseChange contextChange shape
    ((reindexLift family line baseChange contextChange shape).lift parameter value over)).symm.trans
    (congrArg (encodeMap family.family line).apply ((reindexLift family line baseChange contextChange shape).lift_value parameter value over))

/-- Read the complete filler after strict reindexing through the
underlying full path family. -/
theorem reindex_fill_encoding {d : Nat}
    (box : Box (fibrant (family.reindex contextChange)
      (pulledLine family line baseChange contextChange shape)).family.projection d)
    (allowed : Cofibrations.original.allows box.extent) :
    let ambient := family.family.reindexFamilyMap contextChange
    let fullPath := shape.pathMap ambient (family.family.reindexLift contextChange)
    let compact := fibrant (family.reindex contextChange) (pulledLine family line baseChange contextChange shape)
    let encoding := (presentation (family.reindex contextChange) (pulledLine family line baseChange contextChange shape)).encode.thenFamily fullPath
    encoding.value.apply (compact.kan.cchmFilling.fill box allowed) =
      (line.kan family.kan).cchmFilling.fill (encoding.mapBox box) allowed := by
  let ambient := family.family.reindexFamilyMap contextChange
  let fullPath := shape.pathMap ambient (family.family.reindexLift contextChange)
  let pulled := pulledLine family line baseChange contextChange shape
  let encode := (presentation (family.reindex contextChange) pulled).encode
  have preserves : (encode.thenFamily fullPath).Preserves (fibrant (family.reindex contextChange) pulled).kan
      (line.kan family.kan) := FamilyMap.Preserves.thenFamily (first := encode) (next := fullPath)
    (encode_preserves (family.reindex contextChange) pulled)
    (shape.pathMap_preserves ambient (family.family.reindexLift contextChange) (family.reindex_preserves contextChange))
  exact FamilyMap.Preserves.filling (encode.thenFamily fullPath) preserves
    (fun _ => ⟨.literal 0 false, rfl⟩) box allowed

end AmbientReindex

section NamedAmbient

variable {context : Presheaf.{v}} {base : Presheaf.{w}}
  {newContext : Presheaf.{x}} {newBase : Presheaf.{y}}
  (family : Fibrant.{v,u} context) (line : PathLine base family.family.projection)
  (baseChange : Map newBase base) (contextChange : Map newContext context)
  (shape : PathLine.LinePull line baseChange contextChange)
  {named : Fibrant.{x,u} newContext}
  (atNamed : family.reindex contextChange = named)

def namedLine : PathLine newBase named.family.projection :=
  shape.path (family.family.realizedMap contextChange (congrArg Fibrant.family atNamed))
    (family.family.realizedLift contextChange (congrArg Fibrant.family atNamed))

/-- The same strict rule applies when the reindexed ambient family is
given by an equal independently decoded name. -/
theorem reindex_named_fibrant :
    (fibrant family line).reindex baseChange =
      fibrant named (namedLine family line baseChange contextChange shape atNamed) := by
  cases atNamed
  exact reindex_fibrant family line baseChange contextChange shape

theorem reindex_named_code :
    code named (namedLine family line baseChange contextChange shape atNamed) =
      baseChange.thenMap (code family line) :=
  (congrArg Fibrant.classify (reindex_named_fibrant family line baseChange contextChange shape atNamed)).symm.trans
    (classify_change (fibrant family line) baseChange)

def namedProjection :
    FamilyMap (fibrant named (namedLine family line baseChange contextChange shape atNamed)).family.projection
      (fibrant family line).family.projection baseChange :=
  (fibrant family line).family.realizedMap baseChange
    (congrArg Fibrant.family (reindex_named_fibrant family line baseChange contextChange shape atNamed))

def namedLift : (namedProjection family line baseChange contextChange shape atNamed).Lift :=
  (fibrant family line).family.realizedLift baseChange
    (congrArg Fibrant.family (reindex_named_fibrant family line baseChange contextChange shape atNamed))

theorem reindex_named_path_encoding {d : Nat}
    (value : (fibrant named (namedLine family line baseChange contextChange shape atNamed)).family.total.At d) :
    (encodeMap family.family line).apply ((namedProjection family line baseChange contextChange shape atNamed).value.apply value) =
      (shape.pathMap (family.family.realizedMap contextChange (congrArg Fibrant.family atNamed))
        (family.family.realizedLift contextChange (congrArg Fibrant.family atNamed))).value.apply
        ((encodeMap named.family (namedLine family line baseChange contextChange shape atNamed)).apply value) := by
  cases atNamed
  exact reindex_path_encoding family line baseChange contextChange shape value

theorem reindex_named_lift_encoding {d : Nat} (parameter : newBase.At d)
    (value : (fibrant family line).family.total.At d)
    (over : (fibrant family line).family.projection.apply value = baseChange.apply parameter) :
    (shape.pathMap (family.family.realizedMap contextChange (congrArg Fibrant.family atNamed))
        (family.family.realizedLift contextChange (congrArg Fibrant.family atNamed))).value.apply
      ((encodeMap named.family (namedLine family line baseChange contextChange shape atNamed)).apply
        ((namedLift family line baseChange contextChange shape atNamed).lift parameter value over)) =
      (encodeMap family.family line).apply value := by
  cases atNamed
  exact reindex_lift_encoding family line baseChange contextChange shape parameter value over

end NamedAmbient

section Precomposition

variable {context : Presheaf.{v}} {base : Presheaf.{w}} {other : Presheaf.{x}}
  (family : Fibrant.{v,u} context) (line : PathLine base family.family.projection)
  (change : Map other base)

theorem precompose_fibrant :
    (fibrant family line).reindex change = fibrant family (line.precompose change) := by
  refine Fibrant.reindex_equal_of_presentations change (displayed family.family line)
    (displayed family.family (line.precompose change)) (presentation family line)
    (presentation family (line.precompose change)) (line.kan family.kan)
    ((line.precompose change).kan family.kan) (line.precomposeMap change)
    (line.precomposeMap_preserves change family.kan) (fun _ => rfl) ?_
  intro d parameter first next same
  exact Sigma.ext rfl (PathLine.Member.heq_value rfl
    (Sigma.ext rfl (heq_of_eq (congrArg Subtype.val (eq_of_heq same)))))

theorem precompose_code :
    code family (line.precompose change) = change.thenMap (code family line) :=
  (congrArg Fibrant.classify (precompose_fibrant family line change)).symm.trans
    (classify_change (fibrant family line) change)

end Precomposition

end NatCubical.Glue.Sections.StrictSmallDisplayedPaths
