import QuadUnmixed
import QuadLoad

/-!
# Summing the demands of two disjoint rows
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {p k l : I}
variable {K : Finset I} {i j r : I} {v₀ : V}
variable {n : ℕ} {u₀ : V}

variable {b c L : ℝ}

theorem Failure.joint_payment (a : Failure W w f T J 5) (hn : J.card = 33)
    (hs : ∀ R, RowAt f J R → R.card ≤ 15)
    (hp : RowAt f J P) (hq : RowAt f J Q) (hd : Disjoint P Q)
    (hk : K = J \ (P ∪ Q)) (hl : K.Nonempty) (hu : K.card ≤ 4)
    (hb : (b = 4/9 ∧ c = 4/9 ∧ L = 9) ∨ (b = 8/17 ∧ c = 3/7 ∧ L = 9) ∨
      (b = 8/19 ∧ c = 2/7 ∧ L = 13))
    (d : Witness f J P Q K b) (e : Witness f J Q P K c) :
    42 ≤ L * extra W w f J K + (15 - L) * mass w (unmixed W f J K P Q) := by
  have h₁ := a.average_demand hn hp hk hl hu d
  have h₂ := a.average_demand hn hq (by rw [union_comm,hk]) hl hu e
  have ht := add_le_add h₁ h₂
  rw [←sum_add_distrib] at ht
  refine le_trans (by norm_num : (42:ℝ) ≤ 21+21) (ht.trans ?_)
  change _ ≤ L * mass w (pool W f J K) + _
  rw [unmixed,mass,mass,sum_filter,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun v hv => ?_
  obtain ⟨hr,ht⟩ := pool_row (by rw [hk];exact sdiff_subset) hl hv
  have h := mul_le_mul_of_nonneg_left
    (a.cross_load hn hp hq hd hk hl hb d e hr ht (hs _ hr)) (a.fam.pos v)
  rw [←mul_add,mul_assoc]
  refine h.trans (le_of_eq ?_)
  split <;> ring

theorem Failure.joint_impossible (a : Failure W w f T J 5)
    (ho : ∀ i, Pure H W w T (f i)) (hn : J.card = 33) (hz : left W w f T J < 6)
    (hs : ∀ R, RowAt f J R → R.card ≤ 15)
    (hp : RowAt f J P) (hq : RowAt f J Q) (hd : Disjoint P Q)
    (hx : extra W w f J P < 3/2) (hy : extra W w f J Q < 3/2)
    (hk : K = J \ (P ∪ Q)) (hl : 3 ≤ K.card) (hu : K.card ≤ 4)
    (hb : (b = 4/9 ∧ c = 4/9 ∧ L = 9) ∨ (b = 8/17 ∧ c = 3/7 ∧ L = 9) ∨
      (b = 8/19 ∧ c = 2/7 ∧ L = 13 ∧ 3 ≤ left W w f T K))
    (d : Nonempty (Witness f J P Q K b)) (e : Nonempty (Witness f J Q P K c)) : False := by
  have hnK := card_pos.mp (show 0 < K.card by omega)
  have hsub : K ⊆ J := by rw [hk];exact sdiff_subset
  have hm := a.fam.unmixed_lt hp hq hx hy hk hnK
  have ht := a.joint_payment hn hs hp hq hd hk hnK hu
    (hb.imp_right (Or.imp_right fun h => ⟨h.1,h.2.1,h.2.2.1⟩)) d.some e.some
  have he : extra W w f J K + left W w f T K = left W w f T J := by
    unfold left
    linarith only [extra_add (W:=W) (w:=w) (f:=f) hsub]
  have h₂ := a.fam.three_strict ho (a.separated.sub hsub) hl
  rcases hb with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl,h₃⟩
  · linarith only [ht,he,h₂,hz,hm]
  · linarith only [ht,he,h₂,hz,hm]
  · linarith only [ht,he,h₃,hz,hm]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
