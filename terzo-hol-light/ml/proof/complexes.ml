(* ========================================================================= *)
(* Group complexes, chain complexes and linear maps (blueprint: Definitions *)
(* "Group complexes and their homology", "The group complex of a chain       *)
(* complex", "Linear maps and their meaning", "Valid chain complexes",       *)
(* "Valid linear maps and chain maps", "Induced maps"; Lemmas "The group     *)
(* complex of a valid complex", "Elementary complexes", "Operations on       *)
(* maps", "Functoriality and homotopy").                                     *)
(* ========================================================================= *)

needs "proof/combinations.ml";;

type_invention_error := true;;
prioritize_int ();;

(* ------------------------------------------------------------------------- *)
(* Group complexes and their homology.                                       *)
(* ------------------------------------------------------------------------- *)

(* a group complex: abelian groups C n, homomorphisms d n : C n ->
   C (n - 1), and d o d = 0 *)
let group_complex = new_definition
  `group_complex ((C:int->A group),(d:int->A->A)) <=>
     (!n. abelian_group (C n)) /\
     (!n. group_homomorphism (C n,C (n - &1)) (d n)) /\
     (!n x. x IN group_carrier (C n)
            ==> d (n - &1) (d n x) = group_id (C (n - &2)))`;;

(* the n-th homology group of a group complex: the cycles modulo the
   boundaries *)
let complex_homology = new_definition
  `complex_homology ((C:int->A group),(d:int->A->A)) n =
     quotient_group
       (subgroup_generated (C n) (group_kernel (C n,C (n - &1)) (d n)))
       (group_image (C (n + &1),C n) (d (n + &1)))`;;

(* the group complex of a chain complex: the free abelian groups on the
   generators of each degree, and the linear extension of the
   differential *)
let complex_of = new_recursive_definition chain_complex_RECURSION
  `complex_of (Chcm m d) =
     (\n. free_abelian_group {g | m n g}),
     (\n. frag_extend (\g. chain_of (d n g)))`;;

(* the meaning of a linear map on C_n: the linear extension of its values
   on generators *)
let map_frag = new_definition
  `map_frag m n = frag_extend (\g. chain_of (apply_map_generator m n g))`;;

(* ------------------------------------------------------------------------- *)
(* Valid chain complexes.                                                    *)
(* ------------------------------------------------------------------------- *)

(* the comment of chain_complex: the differential of a generator of C_n
   is a combination of generators of C_(n-1), and d o d = 0 *)
let valid_complex = new_recursive_definition chain_complex_RECURSION
  `valid_complex (Chcm m d) <=>
     (!n g. m n g ==> combination_in m (n - &1) (d n g)) /\
     (!n g. m n g ==> frag_extend (\h. chain_of (d (n - &1) h))
                                  (chain_of (d n g)) = frag_0)`;;

(* a list of generators is strictly increasing in the canonical order *)
let strictly_increasing = new_definition
  `strictly_increasing l <=> strictly_sorted_by compare_generator l`;;

(* a valid effective complex: a valid complex, and a strictly increasing
   basis of each C_n *)
let valid_effective = new_recursive_definition
  effective_chain_complex_RECURSION
  `valid_effective (Eff c b) <=>
     valid_complex c /\
     (!n. strictly_increasing (b n)) /\
     (!n g. MEM g (b n) <=> complex_member c n g)`;;

(* the group complex of a valid complex *)
let GROUP_COMPLEX_COMPLEX_OF = prove
 (`!c. valid_complex c ==> group_complex (complex_of c)`,
  HOLE_TAC);;

(* the differential of a combination has the chain of the differential
   of the group complex *)
let DIFFERENTIAL_COMBINATION = prove
 (`!c n x.
     valid_complex c /\ combination_in (complex_member c) n x
     ==> combination_in (complex_member c) (n - &1)
           (differential_combination c x) /\
         chain_of (differential_combination c x) =
         SND (complex_of c) n (chain_of x)`,
  HOLE_TAC);;

(* the carrier of C_n of the group complex: the chains with support in
   C_n *)
let CARRIER_COMPLEX_OF = prove
 (`!c n. group_carrier (FST (complex_of c) n) =
         {x | frag_support x SUBSET {g | complex_member c n g}}`,
  HOLE_TAC);;

(* effective_chain_complex sorts the basis *)
let VALID_EFFECTIVE_CHAIN_COMPLEX = prove
 (`!c b. valid_complex c /\ (!n g. MEM g (b n) <=> complex_member c n g)
         ==> valid_effective (effective_chain_complex c b)`,
  HOLE_TAC);;

(* Lemma "Elementary complexes" *)
let VALID_ZERO_COMPLEX = prove
 (`valid_effective zero_complex`,
  HOLE_TAC);;

let VALID_UNIT_COMPLEX = prove
 (`valid_effective unit_complex`,
  HOLE_TAC);;

let VALID_SYMBOLIC_COMPLEX = prove
 (`!(bt:(int#string)list) (dt:(int#string#(int#string)list)list).
     let c = effective_complex (symbolic_complex bt dt) in
     (!n s t a s'. MEM (n,s,t) dt /\ MEM (a,s') t
                   ==> MEM (n - &1,s') bt) /\
     (!n g. complex_member c n g
            ==> frag_extend (\h. chain_of (differential c (n - &1) h))
                  (chain_of (differential c n g)) = frag_0)
     ==> valid_effective (symbolic_complex bt dt)`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Linear maps.                                                              *)
(* ------------------------------------------------------------------------- *)

(* a valid linear map: it maps generators and combinations of C_n of its
   source to combinations of C_(n+k) of its target, linearly *)
let valid_map = new_recursive_definition linear_map_RECURSION
  `valid_map (Mrph s t k a) <=>
     (!n g. complex_member s n g
            ==> combination_in (complex_member t) (n + k)
                  (apply_map_generator (Mrph s t k a) n g)) /\
     (!n x. combination_in (complex_member s) n x
            ==> combination_in (complex_member t) (n + k)
                  (apply_map (Mrph s t k a) x) /\
                chain_of (apply_map (Mrph s t k a) x) =
                map_frag (Mrph s t k a) n (chain_of x))`;;

(* a chain map: a valid map of degree 0 that commutes with the
   differentials *)
let valid_chain_map = new_definition
  `valid_chain_map f <=>
     valid_map f /\ map_degree f = &0 /\
     !n g. complex_member (map_source f) n g
           ==> map_frag f (n - &1)
                 (chain_of (differential (map_source f) n g)) =
               frag_extend
                 (\h. chain_of (differential (map_target f) n h))
                 (chain_of (apply_map_generator f n g))`;;

(* (a) the elementary maps are valid *)
let VALID_ZERO_MAP = prove
 (`!s t k. valid_map (zero_map s t k)`,
  HOLE_TAC);;

let VALID_IDENTITY_MAP = prove
 (`!c. valid_map (identity_map c)`,
  HOLE_TAC);;

let VALID_DIFFERENTIAL_MAP = prove
 (`!c. valid_complex c ==> valid_map (differential_map c)`,
  HOLE_TAC);;

let VALID_MAP_ON_GENERATORS = prove
 (`!s t k f.
     (!n x. complex_member s n x
            ==> combination_in (complex_member t) (n + k) (f n x))
     ==> valid_map (map_on_generators s t k f)`,
  HOLE_TAC);;

(* (b) a map on a generator is the map on its combination *)
let APPLY_MAP_GENERATOR = prove
 (`!m n x. valid_map m /\ complex_member (map_source m) n x
           ==> apply_map_generator m n x =
               apply_map m (generator_combination n x)`,
  HOLE_TAC);;

(* (c) sums and multiples of maps with the same source, target and
   degree *)
let VALID_ADD_MAPS = prove
 (`!f g. valid_map f /\ valid_map g /\ map_source g = map_source f /\
         map_target g = map_target f /\ map_degree g = map_degree f
         ==> valid_map (add_maps f g) /\
             map_source (add_maps f g) = map_source f /\
             map_target (add_maps f g) = map_target f /\
             map_degree (add_maps f g) = map_degree f /\
             !n x. x IN group_carrier (FST (complex_of (map_source f)) n)
                   ==> map_frag (add_maps f g) n x =
                       frag_add (map_frag f n x) (map_frag g n x)`,
  HOLE_TAC);;

let VALID_SCALE_MAP = prove
 (`!c f. valid_map f
         ==> valid_map (scale_map c f) /\
             map_source (scale_map c f) = map_source f /\
             map_target (scale_map c f) = map_target f /\
             map_degree (scale_map c f) = map_degree f /\
             !n x. x IN group_carrier (FST (complex_of (map_source f)) n)
                   ==> map_frag (scale_map c f) n x =
                       frag_cmul c (map_frag f n x)`,
  HOLE_TAC);;

let VALID_NEGATE_MAP = prove
 (`!f. valid_map f
       ==> valid_map (negate_map f) /\
           map_source (negate_map f) = map_source f /\
           map_target (negate_map f) = map_target f /\
           map_degree (negate_map f) = map_degree f /\
           !n x. x IN group_carrier (FST (complex_of (map_source f)) n)
                 ==> map_frag (negate_map f) n x = frag_neg (map_frag f n x)`,
  HOLE_TAC);;

let VALID_SUBTRACT_MAPS = prove
 (`!f g. valid_map f /\ valid_map g /\ map_source g = map_source f /\
         map_target g = map_target f /\ map_degree g = map_degree f
         ==> valid_map (subtract_maps f g) /\
             map_source (subtract_maps f g) = map_source f /\
             map_target (subtract_maps f g) = map_target f /\
             map_degree (subtract_maps f g) = map_degree f /\
             !n x. x IN group_carrier (FST (complex_of (map_source f)) n)
                   ==> map_frag (subtract_maps f g) n x =
                       frag_sub (map_frag f n x) (map_frag g n x)`,
  HOLE_TAC);;

let VALID_SUM_MAPS = prove
 (`!s t k fs.
     ALL (\f. valid_map f /\ map_source f = s /\ map_target f = t /\
              map_degree f = k) fs
     ==> valid_map (sum_maps s t k fs) /\
         map_source (sum_maps s t k fs) = s /\
         map_target (sum_maps s t k fs) = t /\
         map_degree (sum_maps s t k fs) = k /\
         !n x. x IN group_carrier (FST (complex_of s) n)
               ==> map_frag (sum_maps s t k fs) n x =
                   ITLIST (\f c. frag_add (map_frag f n x) c) fs frag_0`,
  HOLE_TAC);;

(* (d) composites, when the source of g has the generators of the target
   of f *)
let VALID_COMPOSE_MAPS = prove
 (`!g f. valid_map f /\ valid_map g /\
         (!n x. complex_member (map_source g) n x <=>
                complex_member (map_target f) n x)
         ==> valid_map (compose_maps g f) /\
             map_source (compose_maps g f) = map_source f /\
             map_target (compose_maps g f) = map_target g /\
             map_degree (compose_maps g f) = map_degree f + map_degree g /\
             !n x. x IN group_carrier (FST (complex_of (map_source f)) n)
                   ==> map_frag (compose_maps g f) n x =
                       map_frag g (n + map_degree f) (map_frag f n x)`,
  HOLE_TAC);;

let VALID_COMPOSE_MAPS_MEMOIZED = prove
 (`!g f. valid_map f /\ valid_map g /\
         (!n x. complex_member (map_source g) n x <=>
                complex_member (map_target f) n x)
         ==> valid_map (compose_maps_memoized g f) /\
             map_source (compose_maps_memoized g f) = map_source f /\
             map_target (compose_maps_memoized g f) = map_target g /\
             map_degree (compose_maps_memoized g f) =
             map_degree f + map_degree g /\
             !n x. x IN group_carrier (FST (complex_of (map_source f)) n)
                   ==> map_frag (compose_maps_memoized g f) n x =
                       map_frag g (n + map_degree f) (map_frag f n x)`,
  HOLE_TAC);;

let VALID_MEMOIZE_MAP = prove
 (`!f. valid_map f
       ==> valid_map (memoize_map f) /\
           map_source (memoize_map f) = map_source f /\
           map_target (memoize_map f) = map_target f /\
           map_degree (memoize_map f) = map_degree f /\
           !n x. x IN group_carrier (FST (complex_of (map_source f)) n)
                 ==> map_frag (memoize_map f) n x = map_frag f n x`,
  HOLE_TAC);;

(* (e) the same map between complexes with the same generators *)
let VALID_RETARGET_MAP = prove
 (`!m s t. valid_map m /\
           (!n x. complex_member s n x <=>
                  complex_member (map_source m) n x) /\
           (!n x. complex_member t n x <=>
                  complex_member (map_target m) n x)
           ==> valid_map (retarget_map m s t) /\
               map_source (retarget_map m s t) = s /\
               map_target (retarget_map m s t) = t /\
               map_degree (retarget_map m s t) = map_degree m /\
               !n. map_frag (retarget_map m s t) n = map_frag m n`,
  HOLE_TAC);;

(* the meaning of a valid map is a homomorphism C_n -> C_(n+k) *)
let MAP_FRAG_HOMOMORPHISM = prove
 (`!m n. valid_map m
         ==> group_homomorphism
               (FST (complex_of (map_source m)) n,
                FST (complex_of (map_target m)) (n + map_degree m))
               (map_frag m n)`,
  HOLE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Induced maps on homology (Lemma "Functoriality and homotopy").            *)
(* ------------------------------------------------------------------------- *)

(* the map on homology induced by a family of homomorphisms: the class of
   a cycle goes to the class of its image *)
let complex_induced = new_definition
  `complex_induced ((C:int->A group),(d:int->A->A))
                   ((C':int->B group),(d':int->B->B)) f n x =
     right_coset (C' n) (group_image (C' (n + &1),C' n) (d' (n + &1)))
                 ((f:int->A->B) n (@z. z IN x))`;;

(* the hypotheses of the lemma: two group complexes and a chain map
   between them *)
let complex_chain_map = new_definition
  `complex_chain_map ((C:int->A group),(d:int->A->A))
                     ((C':int->B group),(d':int->B->B)) f <=>
     group_complex (C,d) /\ group_complex (C',d') /\
     (!n. group_homomorphism (C n,C' n) (f n)) /\
     (!n x. x IN group_carrier (C n)
            ==> d' n (f n x) = f (n - &1) (d n x))`;;

(* (a) the induced map is a homomorphism, and maps the class of a cycle
   to the class of its image *)
let COMPLEX_INDUCED = prove
 (`!(C:int->A group) d (C':int->B group) d' f n.
     complex_chain_map (C,d) (C',d') f
     ==> group_homomorphism
           (complex_homology (C,d) n,complex_homology (C',d') n)
           (complex_induced (C,d) (C',d') f n) /\
         !z. z IN group_kernel (C n,C (n - &1)) (d n)
             ==> complex_induced (C,d) (C',d') f n
                   (right_coset (C n)
                      (group_image (C (n + &1),C n) (d (n + &1))) z) =
                 right_coset (C' n)
                   (group_image (C' (n + &1),C' n) (d' (n + &1)))
                   (f n z)`,
  HOLE_TAC);;

(* (b) the identity induces the identity, a composite the composite *)
let COMPLEX_INDUCED_ID = prove
 (`!(C:int->A group) d n x.
     group_complex (C,d) /\ x IN group_carrier (complex_homology (C,d) n)
     ==> complex_induced (C,d) (C,d) (\n x. x) n x = x`,
  HOLE_TAC);;

let COMPLEX_INDUCED_COMPOSE = prove
 (`!(C:int->A group) d (C':int->B group) d' (C'':int->C group) d'' f g n x.
     complex_chain_map (C,d) (C',d') f /\
     complex_chain_map (C',d') (C'',d'') g /\
     x IN group_carrier (complex_homology (C,d) n)
     ==> complex_induced (C,d) (C'',d'') (\n x. g n (f n x)) n x =
         complex_induced (C',d') (C'',d'') g n
           (complex_induced (C,d) (C',d') f n x)`,
  HOLE_TAC);;

(* (c) homotopic chain maps induce the same map *)
let COMPLEX_INDUCED_HOMOTOPIC = prove
 (`!(C:int->A group) d (C':int->B group) d' f g k n x.
     complex_chain_map (C,d) (C',d') f /\
     complex_chain_map (C,d) (C',d') g /\
     (!n. group_homomorphism (C n,C' (n + &1)) (k n)) /\
     (!n x. x IN group_carrier (C n)
            ==> group_div (C' n) (f n x) (g n x) =
                group_mul (C' n) (d' (n + &1) (k n x))
                  (k (n - &1) (d n x))) /\
     x IN group_carrier (complex_homology (C,d) n)
     ==> complex_induced (C,d) (C',d') f n x =
         complex_induced (C,d) (C',d') g n x`,
  HOLE_TAC);;

(* (d) a homotopy equivalence induces an isomorphism *)
let COMPLEX_INDUCED_ISOMORPHISM = prove
 (`!(C:int->A group) d (C':int->B group) d' f g k k' n.
     complex_chain_map (C,d) (C',d') f /\
     complex_chain_map (C',d') (C,d) g /\
     (!n. group_homomorphism (C n,C (n + &1)) (k n)) /\
     (!n x. x IN group_carrier (C n)
            ==> group_div (C n) (g n (f n x)) x =
                group_mul (C n) (d (n + &1) (k n x))
                  (k (n - &1) (d n x))) /\
     (!n. group_homomorphism (C' n,C' (n + &1)) (k' n)) /\
     (!n x. x IN group_carrier (C' n)
            ==> group_div (C' n) (f n (g n x)) x =
                group_mul (C' n) (d' (n + &1) (k' n x))
                  (k' (n - &1) (d' n x)))
     ==> group_isomorphism
           (complex_homology (C,d) n,complex_homology (C',d') n)
           (complex_induced (C,d) (C',d') f n)`,
  HOLE_TAC);;
