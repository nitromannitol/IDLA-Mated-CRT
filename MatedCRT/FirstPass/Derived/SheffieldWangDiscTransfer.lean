import MatedCRT.FirstPass.Derived.SheffieldWangDiscShift
import MatedCRT.FirstPass.Derived.SheffieldWangCoupling
import MatedCRT.FirstPass.Derived.SheffieldWangConstantsMoment
import MatedCRT.FirstPass.Derived.LQGMeasureChartInputs

/-!
# From the whole-plane window limits to the envelope bounds on a disc

The envelope statement at the end of the proof of Theorem 1.2 of Sheffield–Wang (2016, pp. 10-11), with the
circle-average clause of Duplantier–Sheffield (2011), Proposition 1.1 (along `2^{-k}`), for the zero-boundary Gaussian
free field on a disc follows from the window limits of the whole-plane field
(`WholePlaneWindowLimits`): the zero-boundary field is coupled with a whole-plane field which is the sum of the
zero-boundary field and a harmonic function on the disc (`exists_wholePlane_extension`), the pairings and circle
averages of the two differ by the harmonic function (mean value property with a radial weight), and the vague
limits are transported with the density `e^{-γ u}` (`envelope_vague_limits_on_disc`). The constants are the
inverses of the Brownian constants `envConst`.

* `MatedCRT.SheffieldWang.sheffieldWangEnvelope_of_windowLimits`: the envelope statement from the window limits.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace MatedCRT.SheffieldWang

open LQGMeasureChart

/-- **The envelope statement on a disc from the whole-plane window limits** (Duplantier–Sheffield (2011),
Proposition 1.1, along `2^{-k}`, and the end of the proof of Theorem 1.2 of Sheffield–Wang (2016), pp. 10-11;
Proposition 2.1 and the mean value property of harmonic functions). -/
theorem sheffieldWangEnvelope_of_windowLimits (hW : WholePlaneWindowLimits) : SheffieldWangEnvelope := by
  intro γ hγ hγ2 f hf c r hr Ω _ P hP h hh hcirc hcv
  refine ⟨fun N => (envConst γ f N true)⁻¹, fun N => (envConst γ f N false)⁻¹,
    fun N => ⟨inv_pos.2 (envConst_pos_of_isMollifier hf N true),
      inv_pos.2 (envConst_pos_of_isMollifier hf N false)⟩, ?_, ?_, ?_⟩
  · simpa using (tendsto_envConst_of_isMollifier hf true).inv₀ one_ne_zero
  · simpa using (tendsto_envConst_of_isMollifier hf false).inv₀ one_ne_zero
  · obtain ⟨Ω', _, P', hP', hC, Hc, uu, hIWP, hrad, hae⟩ := exists_wholePlane_extension hr hh hcv
    have hlim := hW γ hγ hγ2 f hf (Ω × Ω') (P.prod P') inferInstance hC Hc hIWP (hrad f hf)
    have hcvQ : ∀ᵐ q ∂(P.prod P'), IsCircleProcess c r (h q.1) (hcirc q.1) :=
      measurePreserving_fst.quasiMeasurePreserving.ae hcv
    have hq : ∀ᵐ q ∂(P.prod P'), ∃ μ : Measure ℂ,
        QuantumZipper.IsVagueLimitOn (ball c r)
          (fun k => HarmonicBalls.lqgApprox γ (hcirc q.1) (HarmonicBalls.dyadicScale k)) μ ∧
        ∀ N : ℕ, 1 ≤ N →
          QuantumZipper.IsVagueLimitOn (ball c r)
            (fun k => envSup γ f (ball c r) (pairFun (h q.1)) N k)
            (ENNReal.ofReal (envConst γ f N true)⁻¹ • μ) ∧
          QuantumZipper.IsVagueLimitOn (ball c r)
            (fun k => envInf γ f (ball c r) (pairFun (h q.1)) N k)
            (ENNReal.ofReal (envConst γ f N false)⁻¹ • μ) := by
      filter_upwards [hlim, hae, hcvQ] with q hq1 hq2 hcq
      obtain ⟨μ, hμ, hlimq⟩ := hq1
      obtain ⟨hu, hG, hH⟩ := hq2
      exact envelope_vague_limits_on_disc hf (h q.1) hcq (hC q) (Hc q) hu hG hH
        (fun N b => envConst γ f N b) (fun N b => envConst_pos_of_isMollifier hf N b) hμ hlimq
    filter_upwards [Measure.ae_ae_of_ae_prod hq] with ω hω
    obtain ⟨_, hpω⟩ := hω.exists
    exact hpω

end MatedCRT.SheffieldWang
