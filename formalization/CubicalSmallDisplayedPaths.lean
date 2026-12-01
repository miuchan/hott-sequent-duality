import CubicalRussellPathInduction

namespace NatCubical.Glue.Sections.SmallDisplayedPaths

open BoundSides (CubeSub)

universe u v w

variable {context : Presheaf.{v}} {base : Presheaf.{w}}
  (family : Fibrant.{v,u} context) (line : PathLine base family.family.projection)

/-- A path over a specified base line stores only its small displayed
    member and its two endpoint equations. -/
structure Member {d : Nat} (parameter : base.At d) : Type u where
  value : family.family.fibre (line.line parameter)
  endpoint : ∀ side,
    family.family.total.restrict ⟨line.line parameter, value⟩ (CubeSub.close side) =
      (line.endpoint side).apply parameter

namespace Member

variable {family line} {parameter : base.At d}

def encode (member : Member family line parameter) : line.Member parameter :=
  ⟨⟨line.line parameter, member.value⟩, rfl, member.endpoint⟩

private theorem heq_cast {A B : Type u} (same : A = B) (value : A) : HEq value (cast same value) := by
  cases same
  rfl

theorem pair_eq (member : line.Member parameter) :
    member.value = ⟨line.line parameter, cast (congrArg family.family.fibre member.atLine) member.value.2⟩ :=
  Sigma.ext member.atLine (heq_cast _ _)

def decode (member : line.Member parameter) : Member family line parameter where
  value := cast (congrArg family.family.fibre member.atLine) member.value.2
  endpoint side := (congrArg (fun total => family.family.total.restrict total (CubeSub.close side))
    (pair_eq member)).symm.trans (member.endpoint side)

theorem encode_decode (member : line.Member parameter) : (decode (family := family) member).encode = member :=
  eq_of_heq (PathLine.Member.heq_value rfl (pair_eq member).symm)

theorem decode_encode (member : Member family line parameter) : decode member.encode = member := by
  cases member
  rfl

theorem decode_heq {other : base.At d} {first : line.Member parameter} {next : line.Member other}
    (parameters : parameter = other) (same : HEq first next) :
    HEq (decode (family := family) first) (decode next) := by
  subst other
  cases same
  rfl

def restrict (member : Member family line parameter) (sub : CubeSub d e) :
    Member family line (base.restrict parameter sub) :=
  decode (member.encode.restrict sub)

end Member

def displayed : Displayed.{w,u} base where
  fibre := Member family line
  restrict := Member.restrict
  identity member := (Member.decode_heq (base.identity _) (line.displayed.identity member.encode)).trans
    (heq_of_eq member.decode_encode)
  compose {d e f parameter} member first next := by
    change HEq (Member.decode (Member.encode (Member.decode (member.encode.restrict first)) |>.restrict next))
      (Member.decode (member.encode.restrict (first.thenDo next)))
    rw [Member.encode_decode]
    exact Member.decode_heq (base.compose parameter first next) (line.displayed.compose member.encode first next)
  congruent := by
    intro d e parameter member first next same
    exact Member.decode_heq (base.congruent parameter same) (line.displayed.congruent member.encode same)

def encodeMap : Map (displayed family line).total line.displayed.total where
  apply parameter := ⟨parameter.1, parameter.2.encode⟩
  natural parameter sub := Sigma.ext rfl (heq_of_eq (Member.encode_decode (parameter.2.encode.restrict sub)).symm)

def decodeMap : Map line.displayed.total (displayed family line).total where
  apply parameter := ⟨parameter.1, Member.decode parameter.2⟩
  natural parameter sub := by
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact congrArg (fun path : line.Member parameter.1 => Member.decode (path.restrict sub))
      (Member.encode_decode parameter.2)

/-- The small path display inherits the actual chosen Kan structure from
    the ordinary path display. -/
def fibrant : Fibrant.{w,u} base where
  family := displayed family line
  kan := (line.kan family.kan).transfer (encodeMap family line) (decodeMap family line)
    (fun _ => rfl) (fun _ => rfl) (fun parameter => Sigma.ext rfl (heq_of_eq parameter.2.decode_encode))

def code : Map base russellUniverse.{u} := (fibrant family line).classify

theorem decode_code : Russell.decodeFibrant (code family line) = fibrant family line :=
  Russell.decodeFibrant_classify _

end NatCubical.Glue.Sections.SmallDisplayedPaths
