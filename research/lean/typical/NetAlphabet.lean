import FreeGateNames

/-!
# The factorial saving in the count of all circuit pieces
-/
namespace Typical.Circuit
open Finset Filter Function Flagship.Projected
open scoped Classical Topology
noncomputable section
variable {Ω I J G H A B : Type*} {n k w m q v : ℕ} {δ ε d α : ℝ}
variable {S R T U : Set (Bit Ω)} {x y z : Bit Ω} {a : I → Bit Ω}
open ProjectedDictionary

def layer (n m : ℕ) : Dictionary n :=
  univ.filter fun P => m.factorial ≤ (multiplicity n m P).card

def dict (n q : ℕ) : Dictionary n := (range (q+1)).biUnion (layer n)

theorem mem_dict {f : Bit (Assignment (Fin n ⊕ A))} (h : size f q) :
    target f ∈ dict n q := by
  obtain ⟨F,hF,hz,t,ht⟩ := h
  obtain ⟨N,ho,hr⟩ := choose_net ht (hz (Set.mem_singleton _))
  exact mem_biUnion.mpr ⟨F.card,mem_range.mpr (Nat.lt_succ_of_le hF),
    mem_filter.mpr ⟨mem_univ _,orbit rfl ho hr⟩⟩

theorem data_card (n m : ℕ) :
    Fintype.card (Data n m) = (16*(n+3*m+3)^2)^m * (n+3*m+3) := by
  have he : 2+(n+(2*m+1))+m = n+3*m+3 := by omega
  simp only [Data,Net,Rule,Gate,Port,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_sum,Fintype.card_fin,he]
  norm_num [sq]

theorem layer_card (n m : ℕ) :
    (layer n m).card * m.factorial ≤ (16*(n+3*m+3)^2)^m * (n+3*m+3) := by
  calc
    _ = ∑ _P ∈ layer n m, m.factorial := by simp
    _ ≤ ∑ P ∈ layer n m, (multiplicity n m P).card :=
      sum_le_sum fun _ h => (mem_filter.mp h).2
    _ ≤ Fintype.card (Data n m) := by
      unfold multiplicity
      rw [sum_card_fiberwise_eq_card_filter,←card_univ]
      exact card_le_card (filter_subset _ _)
    _ = _ := data_card _ _

theorem small_layer (n m q N V : ℕ) (hm : m ≤ q) (hn : n+3*q+3 ≤ N) (hv : N ≤ V) :
    ((layer n m).card:ℝ) ≤ Real.exp N * (16:ℝ)^q * (V:ℝ)^q * N := by
  have hv' : (1:ℝ) ≤ V := by exact_mod_cast (show 1 ≤ V by omega)
  have h : ((layer n m).card:ℝ) * m.factorial ≤ (16*(N:ℝ)^2)^m * N := by
    exact_mod_cast ((layer_card n m).trans (show (16*(n+3*m+3)^2)^m * (n+3*m+3)
      ≤ (16*N^2)^m*N by
          have : n+3*m+3 ≤ N := by omega
          gcongr))
  calc
    _ ≤ (16*(N:ℝ)^2)^m * N / m.factorial := (le_div_iff₀ (by positivity)).mpr h
    _ = ((N:ℝ)^m / m.factorial) * (16:ℝ)^m * (N:ℝ)^m * N := by rw [mul_pow];ring
    _ ≤ Real.exp N * (16:ℝ)^q * (V:ℝ)^q * N := by
      have hb := Real.pow_div_factorial_le_exp N (by positivity) m
      have hN : (N:ℝ)^m ≤ (V:ℝ)^q :=
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hv) _).trans
          (pow_le_pow_right₀ hv' hm)
      gcongr
      norm_num

theorem dict_card (n q V : ℕ) (hn : n+3*q+3 ≤ V) :
    ((dict n q).card:ℝ) ≤
      Real.exp (19*((n:ℝ)+3*q+3) + q*Real.log V) := by
  let N := n+3*q+3
  have h₁ : (q:ℝ)+1 ≤ N := by exact_mod_cast (show q+1 ≤ N by unfold N;omega)
  have h₂ : (0:ℝ) < V := by exact_mod_cast (show 0 < V by omega)
  have ha : (q:ℝ)+1 ≤ Real.exp N := h₁.trans (by linarith [Real.add_one_le_exp (N:ℝ)])
  have hb : (16:ℝ)^q ≤ Real.exp (16*N) := by
    refine (pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.add_one_le_exp (16:ℝ)] : (16:ℝ) ≤ Real.exp 16) q).trans ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    linarith
  calc
    _ ≤ ((∑ m ∈ range (q+1), (layer n m).card:ℕ):ℝ) := Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ _m ∈ range (q+1), Real.exp N * (16:ℝ)^q * (V:ℝ)^q * N := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun _ hm => small_layer n _ q N V (by have := mem_range.mp hm;omega)
        (le_refl _) hn
    _ = ((q:ℝ)+1) * (Real.exp N * 16^q * (V:ℝ)^q * N) := by simp
    _ ≤ Real.exp N * (Real.exp N * Real.exp (16*N) * (V:ℝ)^q * Real.exp N) := by
      have hc : (N:ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N:ℝ)]
      gcongr
    _ = _ := by
      rw [←Real.exp_log h₂,Real.log_exp,←Real.exp_nat_mul]
      simp only [←Real.exp_add]
      unfold N
      push_cast
      congr 1
      ring

end
end Typical.Circuit
