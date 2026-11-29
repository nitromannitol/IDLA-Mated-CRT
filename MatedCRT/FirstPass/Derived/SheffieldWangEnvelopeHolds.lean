import MatedCRT.FirstPass.Derived.SheffieldWangDiscTransfer
import MatedCRT.FirstPass.Derived.SheffieldWangWindowLimitsHolds

/-!
# The envelope bounds of Sheffield and Wang

`SheffieldWangEnvelope` (LQGMeasureChartInputs.lean) states the envelope part of the proof of Theorem 1.2 of
Sheffield–Wang (2016) (arXiv:1605.06171, pp. 10-11): for a zero-boundary Gaussian free field on a disc and a mollifier
`f`, the upper and lower envelopes of the smooth approximations over the scales `[2^{-(k+1)/N}, 2^{-k/N}]` converge
vaguely to `u N` and `l N` times the LQG measure, with deterministic constants `u N, l N → 1`.

It is proved here from the corresponding statement for the whole-plane free field (`WholePlaneWindowLimits`, proved
by `SheffieldWang.wholePlaneWindowLimits_holds` from the mean and the Markov property of the window and the
L¹ + L² split of Sheffield–Wang (2016), Lemma 3.1) and the transfer from the whole plane to the disc
(`SheffieldWang.sheffieldWangEnvelope_of_windowLimits`: every zero-boundary field on a disc is the zero-boundary part
of a whole-plane field, Gwynne–Miller–Sheffield arXiv:1807.07511, Lemma 2.2, and the harmonic part only shifts the
envelopes).
-/

set_option autoImplicit false

namespace MatedCRT

/-- **The envelope bounds of Sheffield and Wang (2016)** (proof of Theorem 1.2, pp. 10-11), with no hypothesis. -/
theorem sheffieldWangEnvelope_holds : SheffieldWangEnvelope :=
  SheffieldWang.sheffieldWangEnvelope_of_windowLimits SheffieldWang.wholePlaneWindowLimits_holds

end MatedCRT
