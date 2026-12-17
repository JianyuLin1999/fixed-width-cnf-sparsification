import ClauseRatio

/-!
# Exact finite comparison with the number of input clauses
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
open Robust.Design
variable {l : ℕ}

open Robust.Cube


variable [Fintype I] [DecidableEq I] {β : ℝ}

theorem core_clause (x : I × Core k d g) :
    address w l x ∈ forbidden k (layer I (solutions k d g w l)) := by
  obtain ⟨i,u⟩ := x
  have he : rows (address w l (i,u)) i = coreSet u := by
    ext v; simp [address]
  refine mem_forbidden.mpr ⟨?_,fun hh => ?_⟩
  · rw [address,card_image_of_injective _ (fun _ _ he => congrArg Prod.snd he),core_size]
  have hn := (mem_filter.mp (layer_mem.mp hh i)).2
  have hu : u ∈ label (rows (address w l (i,u)) i) := by
    rw [he,label_iff]
  rw [hn] at hu
  exact notMem_empty _ hu

theorem essential (hk : 0 < k) :
    Fintype.card I * Fintype.card (Core k d g) ≤
      (forbidden k (layer I (solutions k d g w l))).card := by
  rw [← Fintype.card_prod,← card_univ]
  exact card_le_card_of_injOn (address w l) (fun x _ => core_clause x) (address_inj hk).injOn

theorem ratio_bound {U e Z C p : ℕ} (hu : 0 < U) (he : (e:ℝ) ≤ β*U)
    (hb' : β ≤ 1) (hc : U*Z ≤ (U+e)*C) (hp : (p:ℝ) ≤ (1-2*β)*Z) :
    (p:ℝ) ≤ (1-β)*C := by
  have hc' : (U:ℝ)*Z ≤ (U+e:ℝ)*C := by exact_mod_cast hc
  have h₀ : (0:ℝ) < U := by exact_mod_cast hu
  have hz : (Z:ℝ) ≤ (1+β)*C := by
    apply le_of_mul_le_mul_left _ h₀
    linarith only [hc',mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) C)]
  rcases le_total (2*β) 1 with ht|ht
  · refine hp.trans ((mul_le_mul_of_nonneg_left hz (by linarith only [ht])).trans ?_)
    linarith only [mul_nonneg (sq_nonneg β) (Nat.cast_nonneg (α:=ℝ) C)]
  have he' : (p:ℝ) ≤ 0 := hp.trans
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
  exact he'.trans (mul_nonneg (by linarith) (by positivity))

def penaltyRate (k t r : ℕ) :=
  (2:ℝ)^t * Real.exp (-(r:ℝ)/2) + Real.exp (-(loss k (k+1)))^r

theorem near_full (hk : 2 ≤ k) (h : Shape k d w k) (hb : β ≤ 1)
    (a : Admissible k (Fintype.card I) w r β) (he : (overhead k:ℝ) ≤ β*fieldSize d)
    {S W : Finset (Finset (I × Var k d (choices d k) w (copies d k)))}
    (hw : Controlled S W)
    (hs : (S.card:ℝ) ≤ (1-2*β)*
      (forbidden k (layer I (solutions k d (choices d k) w (copies d k)))).card) :
    let Z := layer I (solutions k d (choices d k) w (copies d k))
    ((W ∩ Z).card:ℝ) ≤
      penaltyRate k (Fintype.card I) r * Z.card + ((W \ Z).card:ℝ) / (copies d k:ℝ)^r := by
  apply raw_bound hk h a hw
  have hx := ratio_bound (field_pos d) he hb (input_size hk h I) hs
  rwa [Nat.cast_mul,← mul_assoc] at hx

end
end Robust.Explicit
