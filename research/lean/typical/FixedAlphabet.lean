import TableProfit

/-!
# Choosing a single deterministic alphabet before seeing the random relation
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real Color
variable [Fintype J] [DecidableEq J] [Fintype U] [Fintype V]


structure Feasible (k s b m : ℕ) (t : State) (η c : ℝ) : Prop where
  side : 1 ≤ s
  site : 0 < m
  enough : m^k ≤ b
  small : light k s m t
  tail : 1 ≤ η^3 * (s:ℝ)^k
  tilt : (m:ℝ)^k * exp (t.rate * ((t.θ+η)*(s:ℝ)^k)) ≤ (b:ℝ)^k
  eta : 0 < η
  slack : 2*η < t.θ
  pos : 0 < c
  one : c ≤ 1
  trade : c * billK k t ≤ η / 2

def slice (J U : Type) [Fintype J] [Fintype U] := (Fintype.card U:ℝ) ^ Fintype.card J

omit [DecidableEq J] in
theorem sites : slice J (Site s m) = (s:ℝ)^Fintype.card J * (m:ℝ)^Fintype.card J := by
  simp [slice,Site,mul_pow]

theorem margin (hM : 0 < M) (hN : 0 < N) (hd : 0 ≤ x) (hc : 0 < c)
    (hv : c*H ≤ η / 2) :
    (η*c/2)*(x*M) ≤ N * ((c*M/N) * (η*x)) -
      (c*M/N)^2 * (N * (N * ((x/M)*H))) := by
  have he : N*((c*M/N)*(η*x)) - (c*M/N)^2*(N*(N*((x/M)*H))) =
      (η-c*H)*c*(x*M) := by field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg hd hM.le)

theorem fixed_alphabet {t : State} (h : Feasible (Fintype.card J) s b m t η c) :
    ∃ (A : Table J s b m) (D : (Grid J (Site s m) → Color) → Finset (Idx J b)),
    (∀ x, good ((D x).biUnion fun i => cells (box A i)) x) ∧
    (η*c/2) * slice J (Site s m) ≤
      (t.colors.iid _).E (fun x => earn (fun i => cells (box A i)) x (D x)
        - wage (Fintype.card J) s t η * (D x).card) := by
  have hm := h.site
  have hb := lt_of_lt_of_le (pow_pos hm _) h.enough
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero b := ⟨hb.ne'⟩
  let k := Fintype.card J
  let u := c*(m:ℝ)^k/(b:ℝ)^k
  have hc := h.pos
  have hu : 0 ≤ u := by unfold u; positivity
  have hx : u * exp (t.rate * ((t.θ+η)*(s:ℝ)^k)) ≤ 1 := by
    unfold u
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul,mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) h.one).trans h.tilt
  obtain ⟨A,hA⟩ := (trial J s b m).find_small (collision t η)
  obtain ⟨D,hD,hv⟩ := strategy t η A hu h.eta h.slack.le h.tail hx
  refine ⟨A,D,hD,le_trans ?_ hv⟩
  rw [sites]
  have hh := hA.trans (moment t η h.side h.small h.enough)
  apply le_trans _ (sub_le_sub (le_refl _) (mul_le_mul_of_nonneg_left hh (sq_nonneg u)))
  exact margin (by positivity) (by positivity) (by positivity) hc h.trade

end
end Typical.Boxes
