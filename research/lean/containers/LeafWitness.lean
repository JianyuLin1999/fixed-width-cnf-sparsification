import LeafPrice

/-!
# One full transversal gives certificates of exponential relative size
-/
namespace Flagship.Containers.Routing.Leaves
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {H A B : Graph V}
variable {h k m n r s : ℕ} {d b x z p q t : ℝ}

variable [Fintype V]

theorem copy_far (hh : Heavy 1 (h:ℝ) H) (m : ℕ) :
    Resists (blow H m) (blow {univ} m) h := by
  intro I hI E he
  obtain ⟨X,hX,a,rfl⟩ := in_blow.mp he
  rw [mem_singleton.mp hX]
  let Z := downstairs (copy univ a \ I)
  have ht : ∀ F ∈ H, ∃ v ∈ Z, v ∈ F := by
    intro F hf
    obtain ⟨x,hx,hi⟩ := not_subset.mp (hI _ (in_blow.mpr ⟨F,hf,a,rfl⟩))
    obtain ⟨hv,he⟩ := in_copy.mp hx
    exact ⟨x.1,mem_image_of_mem Prod.fst
      (mem_sdiff.mpr ⟨in_copy.mpr ⟨mem_univ _,he⟩,hi⟩),hv⟩
  have hx := pay_points hh zero_le_one Z ht
  rw [mul_one] at hx
  have hz : h ≤ Z.card := by exact_mod_cast hx
  exact hz.trans card_image_le

theorem long_certificate (hh : Heavy 1 (h:ℝ) H) (hm : 0 < m)
    (hl : Fintype.card V < h*2^k) : Certificate (1/m) (blow H m) univ h k := by
  refine ⟨blow {univ} m,?_,copy_far hh m,?_⟩
  · intro E he
    obtain ⟨X,hX,a,rfl⟩ := in_blow.mp he
    rw [mem_singleton.mp hX,count_copy,card_univ]
    exact ⟨subset_univ _,hl⟩
  · intro G hg
    obtain ⟨F,hf,h⟩ := project_price hm (by norm_num : (0:ℝ) ≤ 1) hg
    obtain ⟨Z,hz,-⟩ := hf.1 _ (mem_singleton_self univ)
    have hF := card_pos.mpr (show F.Nonempty from ⟨Z,hz⟩)
    have hb : (1:ℝ) ≤ bill 1 F := by
      have hu : (1:ℝ) ≤ F.card := by exact_mod_cast hF
      simpa [bill_sum] using hu
    exact (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).trans (hb.trans h)

theorem reaches (hs : 0 < s) (hn : 0 < n) (hm : 0 < m) :
    Certificate (1/m) (garden s n m) univ (n*(s+1)) (2*s+1) := by
  refine long_certificate (stock_heavy hs n) hm ?_
  simp only [Board,Part,Slot,Fintype.card_prod,Fintype.card_sum,Fintype.card_finset,
    Fintype.card_fin, pow_succ]
  rw [mul_comm _ n,mul_assoc n]
  apply Nat.mul_lt_mul_of_pos_left _ hn
  have he : 0 < 2^(2*s) := by positivity
  nlinarith

end
end Flagship.Containers.Routing.Leaves
