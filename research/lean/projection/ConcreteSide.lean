import WordTables

/-!
# A side built on the visible variables of the Boolean cube
-/
namespace Robust.Design
open Finset
open scoped Classical
noncomputable section
variable {r d w g l k : ℕ}

def intact (r d g w l : ℕ) : Finset (Zeros r d g w l) :=
  table r d l (univ : Finset (Word r g w))

def device (r d g w l k : ℕ) : Side (Zeros r d g w l) (Core r d g) where
  base := bases r d g w l k
  full := table r d l (lifted r g w)
  label := label
  proxy := fun Z => if Z ∈ intact r d g w l then label Z else ∅

theorem intact_sub : intact r d g w l ⊆ bases r d g w l k := by
  intro Z h
  obtain ⟨b,_,z,hz,x,_,rfl⟩ := mem_table.mp h
  exact base_iff.mpr (Or.inl (build_ok hz b x))

theorem device_norm (r d g w l k : ℕ) :
    (device r d g w l k).norm = (flags r d w l).card*normalization r d g w :=
  full_card _ _ _ _ _

theorem norm_lower (hp : (plans r d w).Nonempty) (hg : 0 < g) (l k : ℕ) :
    ((flags r d w l).card:ℝ) ≤ (device r d g w l k).norm := by
  rw [device_norm,normalization,digit_size]
  have hp' : (1:ℝ) ≤ (plans r d w).card := by exact_mod_cast card_pos.mpr hp
  have hg' : (1:ℝ) ≤ g := by exact_mod_cast hg
  exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hp'
    (one_le_pow₀ (one_le_pow₀ hg')))

theorem device_base (hr : 0 < r) (hp : (plans r d w).Nonempty)
    (hg : 0 < g) (hl : 0 < l) (k : ℕ) :
    (device r d g w l k).Base w := by
  constructor
  · intro Z h
    obtain ⟨b,_,z,hz,x,_,rfl⟩ := mem_table.mp h
    exact base_iff.mpr (Or.inl (build_ok hz b x))
  · apply card_pos.mp
    exact Nat.cast_pos (α:=ℝ) |>.mp ((Nat.cast_pos.mpr (flags_pos r d w hl)).trans_le
      (norm_lower hp hg l k))
  · intro Z h
    obtain ⟨b,_,z,hz,x,hx,rfl⟩ := mem_table.mp h
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    change ((label _).card:ℝ) = _
    rw [build_labels hr hz,active_size (plan_inj hr hz)]
    simp [atom_lift]
  · intro Z _
    simp only [device]
    split_ifs
    · exact Subset.rfl
    exact empty_subset _
  intro Z _
  simp only [device]
  split_ifs with h
  · obtain ⟨b,_,z,hz,x,_,rfl⟩ := mem_table.mp h
    rw [build_labels hr hz]
    exact_mod_cast active_le _ _
  simp

def spoiled (r d g w l k : ℕ) := bases r d g w l k \ intact r d g w l

theorem realize (hr : 0 < r) (hp : (plans r d w).Nonempty)
    (hg : 0 < g) (hl : 0 < l)
    (he : ((spoiled r d g w l k).card:ℝ) ≤ (flags r d w l).card*damage w) :
    Realization (device r d g w l k) w (flags r d w l).card := by
  refine ⟨device_base hr hp hg hl k,by positivity,device_norm _ _ _ _ _ _,?_⟩
  intro f hf
  let P := device r d g w l k
  change (∑ Z ∈ bases r d g w l k, f (P.proxy Z)) ≤ _
  rw [← sum_sdiff (intact_sub (r:=r) (d:=d) (g:=g) (w:=w) (l:=l) (k:=k)),add_comm]
  refine add_le_add ?_ ?_
  · rw [← table_sum hr (univ : Finset (Word r g w)) d l f]
    exact le_of_eq (sum_congr rfl (fun Z h => congrArg f (if_pos h)))
  have hn : ∀ Z ∈ spoiled r d g w l k, f (P.proxy Z) = f ∅ :=
    fun _ h => congrArg f (if_neg (mem_sdiff.mp h).2)
  unfold spoiled at hn
  rw [sum_congr rfl hn,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (he.trans (mul_le_mul_of_nonneg_right
    (norm_lower hp hg l k) (Real.exp_pos _).le)) (hf ∅)

end
end Robust.Design
