import SixSharp

/-!
# Six units of varying weight in an eight-point cube
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {A B C D J K L P Q R S X Y : Finset I} {i j k : I}

theorem Family.octet_active (a : Family W w f T) (ho : ∀ i, Pure H W w T (f i))
    (hs : Separated w f Q) (hQ : Q.card = 8) (hz : left W w f T Q < 7/2) :
    6 ≤ mass w (living W f Q) := by
  have hm (R) (hr : RowAt f Q R) : R.card ≤ 4 :=
    a.four_below_three (by linarith only [hz,a.price_drop hr])
  have b : Octet W w f T Q := ⟨a,hQ,hz,hm,fun _ hr h =>
    a.three_strict ho (hs.sub hr) h,hs⟩
  obtain ⟨D,hD,hh,hc⟩ := b.pairs
  have d : OctAxes f Q D := ⟨hD,hh,hc⟩
  have c := d.cube b (fun i => (ho i).1)
  have pay := joint_pay (W:=W) (w:=w) (f:=f) (K:=D) (fun _ _ => True) hQ
    (fun R hr => ⟨(hh R hr).1.sub.1,(hh R hr).2⟩) (fun R hr i hi => by
      simpa only [true_and] using a.row_pay (hh R hr).1 hi)
  have ha : (D.card:ℝ)*4 ≤ mass w (living W f Q)*4 := by
    unfold mass
    rw [sum_mul]
    refine pay.trans (sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (a.pos v))
    have ht := (mem_filter.mp hv).2
    let E := octMiss D (omissions f Q v)
    have hn := c.avoid (E:=E) (filter_subset _ _) ht.sub.1 ht.ne
      (fun _ h => (mem_filter.mp h).2)
    have h₄ := hm _ ht
    have hu : E.card * (omissions f Q v).card ≤ 4 := by
      generalize E.card = r at *
      obtain ⟨h₁,h₂⟩ := hn
      interval_cases r <;> norm_num at h₂ ⊢ <;> omega
    simp only [and_true]
    exact_mod_cast hu
  rw [hD] at ha
  norm_num at ha
  linarith

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
