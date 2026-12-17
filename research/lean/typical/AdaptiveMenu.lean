import Menu

/-!
# Per-piece lower bounds for varying widths and witness alphabets

The dictionary is the union of precisely those catalogues inexpensive
enough to fit a given description threshold.
-/
namespace Typical.Budget
open Filter Finset Signal Induced Flagship.Projected Flagship.Grouping ProjectedDictionary
open scoped Classical Topology
noncomputable section
variable {n k w p a : ℕ} {ε d r δ : ℝ} {M : ℕ → ℕ} {err : ℕ → ℝ}

def price (n k w a p : ℕ) (δ : ℝ) :=
  δ*(n:ℝ)^k + p*(fee w δ + charge n k w a)

def listed (n k : ℕ) (δ r : ℝ) (s : Label) : Dictionary n :=
  if k ≤ s.1 ∧ price n k s.1 s.2.1 s.2.2 δ ≤ r*n.choose k*Real.log 2
  then catalogue n s.2.1 s.1 s.2.2 else ∅

def adaptive (n k : ℕ) (δ r : ℝ) := menu n k (listed n k δ r)

theorem listed_bound (hn : 0 < n) (hk : 1 ≤ k) (hd : 0 < δ) (hd' : δ ≤ 1)
    (r : ℝ) (s : Label) (hs : s ∈ choices n k) :
    ((listed n k δ r s).card:ℝ) ≤ Real.exp (r*n.choose k*Real.log 2) := by
  rcases s with ⟨w,a,p⟩
  unfold listed
  split_ifs with h
  · exact (count hn hk h.1 (chosen.mp hs).2.2 hd hd' a).trans (Real.exp_le_exp.mpr h.2)
  simp
  positivity

theorem adaptive_lower (hk : 2 ≤ k) (h : Profile.Lower k M err d)
    (hr : r < d) (hd : 0 < δ) (hd' : δ ≤ 1) :
    Tendsto (fun n => prob (successes (edges n k) (adaptive n k δ r) (M n) (err n)))
      atTop (𝓝 0) := by
  apply collective hk h (ε:=(d-r)/2) (by linarith)
  rw [show d-2*((d-r)/2) = r by ring]
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact listed_bound hn (by omega) hd hd' r

theorem cap_book (hp : p ≤ n^k) (a w : ℕ) :
    book (Fin n) (min a (n^k)) w p = book (Fin n) a w p := by
  unfold book
  congr 1
  omega

theorem cap_price (n k w a p : ℕ) (δ : ℝ) :
    price n k w (min a (n^k)) p δ = price n k w a p δ := by
  simp only [price,charge,extra,min_assoc,min_self]

theorem join {S : Set (Assignment (Fin n))}
    (hb : S ∈ book (Fin n) a w p) (hw : k ≤ w) (hw' : w ≤ n^k) (hp : p ≤ n^k)
    (hc : price n k w a p δ ≤ r*n.choose k*Real.log 2) :
    points S ∈ adaptive n k δ r := by
  let b := min a (n^k)
  have ht : price n k w b p δ ≤ r*n.choose k*Real.log 2 := by rwa [cap_price]
  refine mem_biUnion.mpr ⟨(w,b,p),chosen.mpr ⟨hw',min_le_right _ _,hp⟩,?_⟩
  rw [listed,if_pos ⟨hw,ht⟩,catalogue]
  exact mem_image_of_mem points (by rwa [cap_book hp])

end
end Typical.Budget
