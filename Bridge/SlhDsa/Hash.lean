module

public import Bridge.Refine.Array
public import Bridge.SlhDsa.Address
public import HashSig.SLHDSA.Primitives

/-!
# The hash functions of a parameter set

`fips205` reaches its hash functions through the trait `Hashers`, the model through a `Primitives`
bundle. `Refines` says that an instance of the trait computes a bundle, with the encoding of nodes
and seeds as byte arrays. Everything between the hash functions and the signature is proved from
this contract alone, so it holds for every hash family that satisfies it.

The contract asks for `F`, `H` and `T_l` only on the addresses that SLH-DSA uses: canonical ones,
with a layer of one byte and a tree of eight. SHA-2 compresses addresses and is defined only there.
-/

@[expose] public section

open Aeneas Aeneas.Std Result SLHDSA Bridge.Refine fips205

namespace Bridge.SlhDsa

/-- The addresses that SLH-DSA hashes: canonical, with a one-byte layer and an eight-byte tree. -/
structure InDomain (a : SLHDSA.Adrs) : Prop where
  /-- Every field fits its width, and the words that the type does not use are zero. -/
  canonical : a.isCanonical = true
  /-- The layer fits one byte. -/
  layer : a.layer < 256
  /-- The tree index fits eight bytes. -/
  tree : a.tree < 256 ^ 8

/-- An array of nodes from a vector of them. -/
def encodeNodes {Y : Type} {N : Std.Usize} (node : Y ≃ Array Std.U8 N) {m : ℕ} {X : Std.Usize}
    (h : X.val = m) (v : Vector Y m) : Array (Array Std.U8 N) X :=
  Array.from (v.toList.map node) (by simp [h])

/-- The entries of an array of nodes. -/
@[simp] theorem encodeNodes_val {Y : Type} {N : Std.Usize} (node : Y ≃ Array Std.U8 N) {m : ℕ}
    {X : Std.Usize} (h : X.val = m) (v : Vector Y m) :
    (encodeNodes node h v).val = v.toList.map node := by
  rw [encodeNodes, Array.from_val]

/-- Reading an array of nodes. -/
theorem index_encodeNodes {Y : Type} {N : Std.Usize} (node : Y ≃ Array Std.U8 N) {m : ℕ}
    {X : Std.Usize} (h : X.val = m) (v : Vector Y m) (i : Std.Usize) (hi : i.val < m) :
    Array.index_usize (encodeNodes node h v) i = ok (node v[i.val]) := by
  rw [index_eq _ _ (node v[i.val]) (by omega)]
  simp [List.getD_eq_getElem?_getD, hi]

/-- The bytes of a message given in parts. -/
def messageBytes (m : Slice (Slice Std.U8)) : List UInt8 := m.val.flatMap fun s => toBytes s.val

/-- The hash functions `inst` of the translated code compute the primitives `prims` of the model,
with nodes and seeds encoded by `node` and `seed`. -/
structure Refines {T : Type} {K LEN M N : Std.Usize} (inst : hashers.Hashers T K LEN M N) (hs : T)
    {p : Params} (prims : Primitives p) where
  /-- The encoding of nodes. -/
  node : prims.Y ≃ Array Std.U8 N
  /-- The encoding of public seeds. -/
  seed : prims.PkSeed ≃ Array Std.U8 N
  /-- The encoding of a node consists of the bytes that the model reads digits from. -/
  node_val : ∀ y, (node y).val = ofBytes (prims.yToBytes y).toList
  /-- `F`. -/
  f_eq : ∀ s a y, InDomain a →
    inst.f hs (seed s).to_slice (encodeAdrs a) (node y).to_slice = ok (node (prims.F s a y))
  /-- `H`. -/
  h_eq : ∀ s a l r, InDomain a →
    inst.h hs (seed s).to_slice (encodeAdrs a) (node l).to_slice (node r).to_slice =
      ok (node (prims.H s a l r))
  /-- `T_l` on the ends of the WOTS+ chains. -/
  t_l_eq : ∀ s a (h : LEN.val = p.len) (ys : Vector prims.Y p.len), InDomain a →
    inst.t_l hs (seed s).to_slice (encodeAdrs a) (encodeNodes node h ys) =
      ok (node (prims.Tl s a ys.toList))
  /-- `T_l` on the roots of the FORS trees. -/
  t_len_eq : ∀ s a (h : K.val = p.k) (ys : Vector prims.Y p.k), InDomain a →
    inst.t_len hs (seed s).to_slice (encodeAdrs a) (encodeNodes node h ys) =
      ok (node (prims.Tl s a ys.toList))
  /-- The message lengths, in bytes, on which `H_msg` and `PRF_msg` compute the model's: every
  length for SHAKE, and fewer than `2^59` bytes for SHA-2, whose streaming code drops input past
  `2^61 - 1` bytes in all. -/
  msgOk : ℕ → Prop
  /-- A shorter message is accepted too. -/
  msgOk_mono : ∀ a b, a ≤ b → msgOk b → msgOk a
  /-- The messages that `hash_sign` and `hash_verify` build, of at most 2048 bytes, are accepted. -/
  msgOk_small : msgOk 2048
  /-- `H_msg`. -/
  h_msg_eq : ∀ r s root m, msgOk (messageBytes m).length → ∃ d : Array Std.U8 M,
    d.val = ofBytes (prims.Hmsg r s root (messageBytes m)).toList ∧
      inst.h_msg hs (node r).to_slice (seed s).to_slice (node root).to_slice m = ok d

/-- The const generic parameters of the translated code are those of `p`, and `p` is within the
limits of the code's 32-bit and 64-bit arithmetic. -/
structure Sizes (p : Params) (A D H HP K LEN M N : Std.Usize) : Prop where
  /-- The parameters satisfy the relations of FIPS 205. -/
  valid : p.Valid
  /-- `fips205` fixes the Winternitz parameter to 16. -/
  lgw : p.lgw = 4
  /-- The height of a FORS tree. -/
  a_val : A.val = p.a
  /-- The number of layers. -/
  d_val : D.val = p.d
  /-- The height of the hypertree. -/
  h_val : H.val = p.h
  /-- The height of an XMSS tree. -/
  hp_val : HP.val = p.hp
  /-- The number of FORS trees. -/
  k_val : K.val = p.k
  /-- The number of WOTS+ chains. -/
  len_val : LEN.val = p.len
  /-- The length of the message digest. -/
  m_val : M.val = p.m
  /-- The length of a node. -/
  n_val : N.val = p.n
  /-- `fips205` fixes the number of checksum digits to 3. -/
  len2_eq : p.len2 = 3
  /-- Nodes have at most 32 bytes. -/
  n_le : p.n ≤ 32
  /-- The bit buffer of `base_2b` holds a FORS index and seven more bits. -/
  a_le : p.a ≤ 15
  /-- There are at most 64 FORS trees. -/
  k_le : p.k ≤ 64
  /-- A layer number fits a byte. -/
  d_le : p.d ≤ 64
  /-- A leaf index of an XMSS tree fits a `u32`. -/
  hp_le : p.hp ≤ 24
  /-- A tree index fits a `u64`. -/
  tree_le : p.h - p.hp ≤ 64
  /-- There are at least two layers: the code's mask for the tree index needs a bit. -/
  tree_pos : 0 < p.h - p.hp

end Bridge.SlhDsa
