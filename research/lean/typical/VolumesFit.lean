import Volume

/-!
# Uniform multi-vertex counts

Solving the two recursions together preserves the same multiplicative
error for ordinary extensions and intersections of child extensions.
-/
namespace Typical.Extensions
open Finset Trials Signal Induced
open scoped Classical
noncomputable section
variable {k n i b p t Q : ℕ} {X Y : Point n} {H : Graph n k} {h e : ℝ}

theorem sum_around {I : Type*} (s : Finset I) {u v : ℝ} (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hh : 0 ≤ h) (hh' : h ≤ 1) (he : h ≤ e)
    (hs : Around h u s.card) (f : I → ℝ) (hf : ∀ x ∈ s, Around e v (f x)) :
    Around (3*e) (u*v) (∑ x ∈ s, f x) := by
  have he' := hh.trans he
  have hl : u-h*u ≤ (s.card:ℝ) := by linarith [hs.1]
  have hr : (s.card:ℝ) ≤ u+h*u := by linarith [hs.2]
  have hx : (s.card:ℝ) ≤ 2*u := by linarith [mul_le_mul_of_nonneg_right hh' hu]
  have h₁ := mul_le_mul_of_nonneg_left hx he'
  have h₂ := mul_le_mul_of_nonneg_right he hu
  constructor
  · apply le_trans _ (sum_le_sum (s:=s) (f:=fun _ => (1-e)*v) (fun x h => (hf x h).1))
    rw [sum_const,nsmul_eq_mul,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hv
  · apply le_trans (sum_le_sum (s:=s) (g:=fun _ => (1+e)*v) (fun x h => (hf x h).2)) _
    rw [sum_const,nsmul_eq_mul,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hv

theorem Rows.multiple (hr : Rows H Q h) (hk : 0 < k) (hn : 0 < n)
    (hh : 0 ≤ h) (hh' : h ≤ 1) (hs : Shape i b X Y) (hq : b+t ≤ Q) :
    Around (3^t*h) (target n k i b t) (joint H X Y t).card := by
  induction t generalizing X Y i b with
  | zero =>
    rw [target_zero,joint_zero,card_singleton,Nat.cast_one,pow_zero,one_mul]
    exact ⟨by linarith,by linarith⟩
  | succ t ih =>
    have hb : b ≤ Q := by omega
    have hm := (mean_pos hn k i b).le
    have hv := (target_pos hn k (i+1) (b+1) t).le
    have he : h ≤ 3^t*h := le_mul_of_one_le_left hh (one_le_pow₀ (by norm_num))
    have hx := sum_around (both H X Y) hm hv hh hh' he (hr.fit hs hb)
      (fun v => ((joint H (insert v X) (insert v Y) t).card:ℝ))
      (fun _ hv => ih (hs.advance hv) (by omega))
    rw [← card_first,← target_step hk hn hs.le,← mul_assoc 3,← pow_succ'] at hx
    have hz : 0 < (t:ℝ)+1 := by positivity
    constructor
    · apply le_of_mul_le_mul_left _ hz
      rw [mul_left_comm]
      exact hx.1
    · apply le_of_mul_le_mul_left _ hz
      rw [mul_left_comm ((t:ℝ)+1) (1+_)]
      exact hx.2

theorem Rows.growth (hr : Rows H Q h) (hk : 0 < k) (hn : 0 < n)
    (hh : 0 ≤ h) (hh' : h ≤ 1) (hq : X.card+p ≤ Q) :
    Around (3^p*h) (ideal n k X.card p) (grows H X p).card := by
  have ht := hr.multiple hk hn hh hh' (Shape.self X) hq
  rwa [target_self hn,joint_self] at ht

theorem Rows.child (hr : Rows H Q h) (hk : 0 < k) (hn : 0 < n)
    (hh : 0 ≤ h) (hh' : h ≤ 1) (hq : X.card+1+p ≤ Q)
    {v : Fin n} (hv : v ∈ nexts H X) :
    Around (3^p*h) (ratio n k X.card p * ideal n k X.card p) (grows H (insert v X) p).card := by
  have hc := card_insert_of_notMem (mem_nexts.mp hv).1
  have ht := hr.growth hk hn hh hh' (X:=insert v X) (p:=p) (by rw [hc]; exact hq)
  rwa [hc,ideal_next hk hn X.card] at ht

theorem Rows.neighbors (hr : Rows H Q h) (hk : 0 < k) (hn : 0 < n)
    (hh : 0 ≤ h) (hh' : h ≤ 1) (hq : X.card+1+p ≤ Q)
    {v w : Fin n} (hv : v ∈ nexts H X) (hw : w ∈ nexts H X) (hne : v ≠ w) :
    Around (3^p*h) (ratio n k X.card p ^ 2 * ideal n k X.card p)
      (grows H (insert v X) p ∩ grows H (insert w X) p).card := by
  have ht := hr.multiple hk hn hh hh'
    (Shape.neighbors (mem_nexts.mp hv).1 (mem_nexts.mp hw).1 hne) hq
  rw [target_neighbors hk hn] at ht
  exact ht

end
end Typical.Extensions
