import CubicalRussellPathInduction
import CubicalStrictSmallPathKan

namespace NatCubical.Glue.Sections.SmallDisplayedPaths

open BoundSides (CubeSub)

universe u v w

variable {context : Presheaf.{v}} {base : Presheaf.{w}}
  (family : Fibrant.{v,u} context) (line : PathLine base family.family.projection)

/-- The small member stores its ambient fibre value with the two
signed endpoint tests. The subtype representation is stable under
strict reindexing of the ambient family and the line. -/
abbrev Member {d : Nat} (parameter : base.At d) : Type u :=
  StrictSmallDisplayedPaths.Member family.family line parameter

namespace Member

variable {family line} {parameter : base.At d}

abbrev value (member : Member family line parameter) := member.val

theorem endpoint (member : Member family line parameter) (side : Bool) :
    family.family.total.restrict ⟨line.line parameter, member.value⟩ (CubeSub.close side) =
      (line.endpoint side).apply parameter :=
  (StrictSmallDisplayedPaths.Member.encode member).endpoint side

abbrev encode (member : Member family line parameter) := StrictSmallDisplayedPaths.Member.encode member

theorem pair_eq (member : line.Member parameter) :
    member.value = ⟨line.line parameter, cast (congrArg family.family.fibre member.atLine) member.value.2⟩ :=
  StrictSmallDisplayedPaths.Member.pair_eq member

abbrev decode (member : line.Member parameter) : Member family line parameter :=
  StrictSmallDisplayedPaths.Member.decode member

theorem encode_decode (member : line.Member parameter) : (decode (family := family) member).encode = member :=
  StrictSmallDisplayedPaths.Member.encode_decode member

theorem decode_encode (member : Member family line parameter) : decode (encode member) = member :=
  StrictSmallDisplayedPaths.Member.decode_encode member

theorem decode_heq {other : base.At d} {first : line.Member parameter} {next : line.Member other}
    (parameters : parameter = other) (same : HEq first next) :
    HEq (decode (family := family) first) (decode next) :=
  StrictSmallDisplayedPaths.Member.decode_heq parameters same

abbrev restrict (member : Member family line parameter) (sub : CubeSub d e) : Member family line (base.restrict parameter sub) :=
  StrictSmallDisplayedPaths.Member.restrict member sub

end Member

abbrev displayed : Displayed.{w,u} base := StrictSmallDisplayedPaths.displayed family.family line

abbrev encodeMap : Map (displayed family line).total line.displayed.total :=
  StrictSmallDisplayedPaths.encodeMap family.family line

abbrev decodeMap : Map line.displayed.total (displayed family line).total :=
  StrictSmallDisplayedPaths.decodeMap family.family line

/-- The small path display inherits the actual chosen Kan structure from
    the ordinary path display. -/
abbrev fibrant : Fibrant.{w,u} base := StrictSmallDisplayedPaths.fibrant family line

def code : Map base russellUniverse.{u} := (fibrant family line).classify

theorem decode_code : Russell.decodeFibrant (code family line) = fibrant family line :=
  Russell.decodeFibrant_classify _

end NatCubical.Glue.Sections.SmallDisplayedPaths
