import WeissEightSigned00
import WeissEightSigned01
import WeissEightSigned02
import WeissEightSigned03
import WeissEightSigned04
import WeissEightSigned05
import WeissEightSigned09
import WeissEightSigned14
import WeissEightSigned19
import WeissEightSigned20
import WeissEightSignedBatch0
import WeissEightSignedBatch3
import WeissSignedBoundaries
import WeissPackedTargets8

namespace WeissExecutableCount


private def pageRows96 : List SignedClass := [
  .excluded signed331 12518114,
  .excluded signed227 16417506,
  .excluded signed94 11789512,
  .excluded signed536 16434817,
  .excluded signed153 14423339,
  .excluded signed55 16434824,
  .excluded signed55 16434768,
  .excluded signed38 16434754,
  .excluded signed29 16205378,
  .excluded signed93 14054600,
  .excluded signed11 16434754,
  .excluded signed314 16418073,
  .excluded signed73 16405704,
  .excluded signed4 16418577,
  .excluded signed4 16418577,
  .excluded signed6 16434705,
  .excluded signed4 12519185,
  .excluded signed4 16418577,
  .excluded signed943 14038087,
  .excluded signed530 16433872,
  .excluded signed227 16275028,
  .excluded signed317 14123683,
  .excluded signed55 16433872,
  .excluded signed38 16433858,
  .excluded signed29 16204482,
  .excluded signed4 16418465,
  .excluded signed4 16418465,
  .excluded signed6 16433361,
  .excluded signed4 12519633,
  .excluded signed4 16419025,
  .excluded signed21 16433690,
  .excluded signed21 16433690,
  .excluded signed11 16433242,
  .excluded signed4 16433361,
  .excluded signed4 16433361,
  .excluded signed4 16419025,
  .excluded signed943 14038031,
  .excluded signed943 16434824,
  .excluded signed38 16433690,
  .excluded signed29 16204314,
  .excluded signed6 16433361,
  .excluded signed4 12519633,
  .excluded signed4 16419025,
  .excluded signed21 16433690,
  .excluded signed11 16433242,
  .excluded signed4 16433361,
  .excluded signed4 16433361,
  .excluded signed4 16419025,
  .excluded signed4 16434705,
  .excluded signed4 16434705,
  .excluded signed4 12519185,
  .excluded signed4 16418577,
  .excluded signed4 16419025,
  .excluded signed4 16433361,
  .excluded signed4 16433361,
  .excluded signed4 16419025,
  .excluded signed4 16419025,
  .excluded signed4 16419025,
]

theorem verifyPage96 : ∃ rows, checkSignedPage (packed8[96]?.getD #[]) rows = true :=
  ⟨pageRows96, by decide +kernel⟩


end WeissExecutableCount
