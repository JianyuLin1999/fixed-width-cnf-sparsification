import SeventeenEightPairs
import SeventeenCommon

/-!
# The unused budget of six half-trace tests
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {i j : I} {k : ℕ}
variable {K D : Finset (Finset I)} {l p q r : I} {u₀ : V}

structure OctAxes (f : I → Finset V) (Q : Finset I) (K : Finset (Finset I)) : Prop where
  size : K.card = 6
  half : ∀ A ∈ K, RowAt f Q A ∧ A.card = 4
  opp : ∀ A ∈ K, Q \ A ∈ K

def octMiss (K : Finset (Finset I)) (R : Finset I) :=
  K.filter fun A => Disjoint A R

def octLoss (K : Finset (Finset I)) (R : Finset I) :=
  8 - (R.card + (octMiss K R).card * R.card)

theorem OctAxes.hit (d : OctAxes f Q K) (a : Octet W w f T Q)
    (hs : S ⊆ Q) : (octMiss K S).card * S.card + S.card ≤ 8 := by
  exact six_hit_count d.size hs a.size
    (fun A h => ⟨(d.half A h).1.sub.1,(d.half A h).2⟩)
    (fun A h B h' => a.two_inter (d.half A h).1 (d.half A h).2 (d.half B h').1)

theorem Octet.reserve (a : Octet W w f T Q) (d : OctAxes f Q K) :
    (∑ v ∈ living W f Q, w v * (octLoss K (omissions f Q v) : ℝ)) < 4 := by
  have hc := joint_pay (w:=w) (W:=W) (f:=f) (K:=K) (fun _ _ => True) a.size
    (fun A ha => ⟨(d.half A ha).1.sub.1,(d.half A ha).2⟩) (fun A ha i hi => by
      simpa using a.fam.row_pay (d.half A ha).1 hi)
  rw [d.size] at hc
  push_cast at hc
  have hm := a.fam.marker_cost Q
  rw [a.size] at hm
  push_cast at hm
  suffices 6 * 4 + (∑ v ∈ living W f Q, w v * (octLoss K (omissions f Q v) : ℝ)) ≤
      8 * left W w f T Q by linarith only [this,a.low]
  refine (add_le_add hc (le_refl _)).trans (le_trans ?_ hm)
  rw [←sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  have ht := d.hit a (S:=omissions f Q v) (filter_subset _ _)
  simp only [and_true,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (a.fam.pos v)
  unfold octLoss
  rw [← Nat.cast_mul,← Nat.cast_add]
  apply Nat.cast_le.mpr
  unfold octMiss at *
  omega

theorem Octet.reserve_set (a : Octet W w f T Q) (d : OctAxes f Q K)
    {U : Finset V} (hs : U ⊆ living W f Q)
    (hb : ∀ v ∈ U, k ≤ octLoss K (omissions f Q v)) : mass w U * (k:ℝ) < 4 := by
  rw [mass,sum_mul]
  refine lt_of_le_of_lt (le_trans (sum_le_sum fun v hv =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hb v hv)) (a.fam.pos v)) ?_) (a.reserve d)
  exact sum_le_sum_of_subset_of_nonneg hs (fun v _ _ =>
    mul_nonneg (a.fam.pos v) (Nat.cast_nonneg _))

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
