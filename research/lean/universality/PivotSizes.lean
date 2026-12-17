import PivotRound

/-!
# A simultaneous supply condition on the chosen grid
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}


def grid (n d b : ℕ) (a : ℝ) :=
  (((range (n.log2+1)) ×ˢ (range (4*b+1))).image
    (fun p => n%d + p.2 * 2^p.1 * d)).filter (fun s => s ≤ n ∧ (s:ℝ) ≤ a*n)

theorem grid_count (n d b : ℕ) (a : ℝ) :
    (grid n d b a).card ≤ (n.log2+1)*(4*b+1) := by
  refine (card_filter_le ..).trans (card_image_le.trans ?_)
  simp

theorem grid_residue (hs : s ∈ grid n d b a) :
    s ≤ n ∧ (s:ℝ) ≤ a*n ∧ ∃ t, s+t*d = n := by
  obtain ⟨hs,hl,h'⟩ := mem_filter.mp hs
  obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hs
  refine ⟨hl,h',n/d - j*2^i,?_⟩
  change n%d + j*2^i*d ≤ n at hl
  change n%d + j*2^i*d + (n/d-j*2^i)*d = n
  rw [Nat.sub_mul]
  have := Nat.mod_add_div' n d
  omega

theorem grid_base (h : ((n%d:ℕ):ℝ) ≤ a*n) (b : ℕ) :
    n%d ∈ grid n d b a := by
  exact mem_filter.mpr ⟨mem_image.mpr ⟨(0,0),by simp,by simp⟩,Nat.mod_le ..,h⟩

theorem grid_pick (hd : 0 < d) (hb : 2 ≤ b)
    (hm : m+t*d = n) (hx : (m:ℝ) ≤ a*n) :
    ∃ s ∈ grid n d b a, fits d b m s := by
  have h₀ : n%d + m/d*d = m := by
    rw [←hm,Nat.add_mul_mod_self_right]
    exact Nat.mod_add_div' ..
  have h₁ : m/d ≤ n := (Nat.div_le_self ..).trans (by omega)
  have put (i j : ℕ) (hi : i ≤ n.log2) (hj : j ≤ 4*b) (h : j*2^i ≤ m/d) :
      n%d + j*2^i*d ∈ grid n d b a := by
    have hh : n%d + j*2^i*d ≤ m := (Nat.add_le_add_left (Nat.mul_le_mul_right d h) _).trans_eq h₀
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(i,j),mem_product.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le hi),mem_range.mpr (Nat.lt_succ_of_le hj)⟩,rfl⟩,
      by omega,(Nat.cast_le.mpr hh).trans hx⟩
  by_cases hv : 2*b ≤ m/d
  · obtain ⟨i,hi,j,hj,hu,hv,hw⟩ := round_blocks hb hv
    refine ⟨_,put i j (hi.trans (log_smaller h₁)) hj hu,?_⟩
    have h₂ := Nat.mul_le_mul_right d hu
    have he : m - (n%d + j*2^i*d) = (m/d-j*2^i)*d := by
      rw [Nat.sub_mul];omega
    have h₃ := Nat.mul_le_mul_right d hv
    rw [Nat.succ_mul,mul_assoc b] at h₃
    have h₄ := Nat.mul_le_mul_right d hw
    rw [mul_assoc b,mul_assoc 2] at h₄
    have := Nat.mod_lt n hd
    unfold fits
    rw [he]
    omega
  refine ⟨m,?_,le_rfl,by simp,Or.inr ?_⟩
  · simpa only [pow_zero,mul_one,h₀] using put 0 (m/d) (by omega) (by omega) (by simp)
  have := Nat.mod_lt n hd
  nlinarith [Nat.mul_le_mul_right d (show m/d+1 ≤ 2*b by omega)]

end
end Flagship.Containers.Routing.Universality.Pivot
