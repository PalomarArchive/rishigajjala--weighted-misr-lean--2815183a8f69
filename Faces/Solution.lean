import Faces.Bags
import Faces.Layout

/-! Complete proof of the finite geometry underlying the exposed layer. -/

namespace Faces

theorem faceTheorem : FaceTheorem :=
  ⟨bagTheorem,replacementTheorem,layoutTheorem,incomingTheorem,sizeTheorem⟩

end Faces
