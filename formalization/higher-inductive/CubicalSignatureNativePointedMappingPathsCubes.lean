import CubicalSignatureNativePointedMappingPaths
import CubicalSignatureNativePointedCubeCalculus

namespace NatCubical.Glue.Sections.SignatureNativePointedMappingPaths

open SignatureIdentityCompiler (Context)
open SignatureNativePointedRoofs (Model Roof Refinement)
open SignatureNativePointedCubeCalculus (Cube)

universe u

noncomputable section

variable {B : Context.{u}} {source target : Model B}

namespace CoherentMap

def toCube (value : CoherentMap source target) : Cube source target 0 :=
  Cube.ofZero value.arrow value.homotopy value.lower value.upper

def ofCube (value : Cube source target 0) : CoherentMap source target :=
  ⟨value.value.atZero, value.zeroPath, value.zeroPath_lower, value.zeroPath_upper⟩

private theorem ext {first next : CoherentMap source target}
    (arrow : first.arrow = next.arrow) (path : first.homotopy = next.homotopy) : first = next := by
  cases first
  cases next
  cases arrow
  cases path
  rfl

theorem ofCube_toCube (value : CoherentMap source target) : ofCube value.toCube = value := by
  have found := Cube.ofZero_reads value.arrow value.homotopy value.lower value.upper
  exact ext found.1 found.2

theorem toCube_ofCube (value : Cube source target 0) : (ofCube value).toCube = value :=
  Cube.ofZero_reconstructs value

end CoherentMap

/-- The concrete rank-zero cube uses the original strict pointed roof and records
the whole point path read from its marked left leg. -/
def cubeOfRoof (roof : Roof source target) : Cube source target 0 :=
  (ofRoof roof).toCube

def roofOfCube (cube : Cube source target 0) : Roof source target :=
  (CoherentMap.ofCube cube).toRoof

theorem roofOfCube_cubeOfRoof (roof : Roof source target) :
    roofOfCube (cubeOfRoof roof) = (ofRoof roof).toRoof :=
  congrArg CoherentMap.toRoof (CoherentMap.ofCube_toCube (ofRoof roof))

def refineToCube (roof : Roof source target) :
    Refinement roof (roofOfCube (cubeOfRoof roof)) :=
  (roofOfCube_cubeOfRoof roof).symm ▸ toMappingPath roof

end
end NatCubical.Glue.Sections.SignatureNativePointedMappingPaths
