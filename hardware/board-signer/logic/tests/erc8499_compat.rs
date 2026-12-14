// Public BIP-39 zero entropy test phrase. Use the board's kept-node setup path.
use winterlock_board::keys;
use winterlock_core::{hex::encode0x, leansphincs_f};

#[test]
fn both_board_paths_match_the_pinned_admin_owners() {
    let v: serde_json::Value = serde_json::from_str(include_str!("../../../../core/tests/vectors/erc8499_versions.json")).unwrap();
    for (path, name) in [(keys::Derivation::Direct, "direct"), (keys::Derivation::Evm, "subroot")] {
        let root = keys::admin_root(&[0; 16], path).unwrap();
        let (plan, seed) = keys::key_plan(&root);
        let mut nodes = vec![[0; 16]; plan.count as usize];
        leansphincs_f::nodes(&plan.p, &seed, plan.level, plan.first, &mut nodes);
        let key = keys::key_from_nodes(&root, nodes).unwrap().public_key();
        let expected = &v[name]["winterlock"];
        assert_eq!(encode0x(&key), expected["key"]);
        assert_eq!(encode0x(&keys::admin_owner(&key).unwrap()), expected["owner"]);
    }
}
