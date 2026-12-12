module

public import Faces.Bags
public import Faces.Layout

@[expose] public section

/-! Complete proof of the finite geometry underlying the exposed layer. -/

namespace Faces

theorem faceTheorem : FaceTheorem :=
  ⟨bagTheorem,replacementTheorem,layoutTheorem,incomingTheorem,sizeTheorem⟩

end Faces
