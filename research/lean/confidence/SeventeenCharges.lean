import SeventeenBits

/-!
# Twelve unit charges on a six-row
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S A B : Finset I} {m : ℕ} {i j k l : I} {v₀ : V}

def edgeFee (A : Finset I) (i : I) (R : Finset I) : ℕ :=
  if Disjoint A R ∧ i ∈ R then 1 else 0

def fees (W : Finset V) (w : V → ℝ) (f : I → Finset V) (Q : Finset I) (g : Finset I → ℕ) :=
  ∑ v ∈ living W f Q, w v * g (omissions f Q v)

theorem Family.edge_fee (a : Family W w f T) (ha : RowAt f Q A) (hi : i ∈ Q \ A) :
    1 ≤ fees W w f Q (edgeFee A i) := by
  simpa [fees,edgeFee,mass,sum_filter] using a.row_pay ha hi

theorem fees_add {g h : Finset I → ℕ} :
    fees W w f Q (fun R => g R + h R) = fees W w f Q g + fees W w f Q h := by
  simp [fees,mul_add,sum_add_distrib]

set_option maxHeartbeats 800000 in
theorem SixChoice.six_positions (a : SixChoice W w f T J Q)
    (ho : ∀ i, Pure H W w T (f i)) (x y u v c d : I)
    (h0 : RowAt f Q {u,v,d}) (y0 : y ∈ Q \ {u,v,d}) (c0 : c ∈ Q \ {u,v,d})
    (h1 : RowAt f Q {x,y,c}) (u1 : u ∈ Q \ {x,y,c}) (d1 : d ∈ Q \ {x,y,c})
    (h2 : RowAt f Q {u,v,c}) (x2 : x ∈ Q \ {u,v,c}) (d2 : d ∈ Q \ {u,v,c})
    (h3 : RowAt f Q {x,y,d}) (v3 : v ∈ Q \ {x,y,d}) (c3 : c ∈ Q \ {x,y,d})
    (h4 : RowAt f Q {y,v,d}) (x4 : x ∈ Q \ {y,v,d}) (u4 : u ∈ Q \ {y,v,d})
    (h5 : RowAt f Q {x,u,c}) (y5 : y ∈ Q \ {x,u,c}) (v5 : v ∈ Q \ {x,u,c}) : False := by
  have hm : fees W w f Q (fun R =>
      edgeFee {u,v,d} y R +
      edgeFee {u,v,d} c R +
      edgeFee {x,y,c} u R +
      edgeFee {x,y,c} d R +
      edgeFee {u,v,c} x R +
      edgeFee {u,v,c} d R +
      edgeFee {x,y,d} v R +
      edgeFee {x,y,d} c R +
      edgeFee {y,v,d} x R +
      edgeFee {y,v,d} u R +
      edgeFee {x,u,c} y R +
      edgeFee {x,u,c} v R) ≤ mass w (living W f Q) * 2 := by
    rw [mass,sum_mul]
    exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
      (by exact_mod_cast endpoint_load (omissions f Q r) x y u v c d) (a.bad.fam.pos r)
  simp only [fees_add] at hm
  have hx := (mem_sdiff.mp x2).1
  linarith only [hm,a.cheap,a.omit_bound ho hx,joint_omitted ho hx,
    a.bad.fam.edge_fee h0 y0,
    a.bad.fam.edge_fee h0 c0,
    a.bad.fam.edge_fee h1 u1,
    a.bad.fam.edge_fee h1 d1,
    a.bad.fam.edge_fee h2 x2,
    a.bad.fam.edge_fee h2 d2,
    a.bad.fam.edge_fee h3 v3,
    a.bad.fam.edge_fee h3 c3,
    a.bad.fam.edge_fee h4 x4,
    a.bad.fam.edge_fee h4 u4,
    a.bad.fam.edge_fee h5 y5,
    a.bad.fam.edge_fee h5 v5]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
