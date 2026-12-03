import FateWorld.FateV2.Loop.EndToEnd
import FateWorld.FateV2.Predict.WorldModel
open FateV2.Predict
open FateV2.Loop.EndToEnd
namespace TestProbe
variable (W : WorldModel)
variable [NormedAddCommGroup W.frame.X.Carrier]
noncomputable def testNorm (xobs : W.frame.X.Carrier) : ℝ := ‖xobs‖
#check @testNorm
end TestProbe