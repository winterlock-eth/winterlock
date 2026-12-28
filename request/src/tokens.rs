//! The tokens a signing device names, so that every device shows the same amount. A request carries
//! no token metadata: any contract can claim a symbol. The tests compare the list with
//! contracts/flat-tokens.json, which the extension's list follows too.
use winterlock_core::{
    flat_owner::Address,
    hex::h20,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Token {
    pub chain: u64,
    pub address: Address,
    pub symbol: &'static str,
    /// For U256::format_units.
    pub decimals: usize,
}

pub const TOKENS: &[Token] = &[
    Token { chain: 1, address: h20("A0b86991c6218b36c1d19D4a2e9Eb0cE3606eB48"), symbol: "USDC", decimals: 6 },
    Token { chain: 8_453, address: h20("833589fCD6eDb6E08f4c7C32D4f71b54bdA02913"), symbol: "USDC", decimals: 6 },
    Token { chain: 31_337, address: h20("972BDc7C58Eb189A389B57138ea353ea8d95a634"), symbol: "TST", decimals: 6 },
    Token { chain: 42_161, address: h20("af88d065e77c8cC2239327C5EDb3A432268e5831"), symbol: "USDC", decimals: 6 },
    Token { chain: 84_532, address: h20("036CbD53842c5426634e7929541eC2318f3dCF7e"), symbol: "USDC", decimals: 6 },
    Token { chain: 421_614, address: h20("75faf114eafb1BDbe2F0316DF893fd58CE46AA4d"), symbol: "USDC", decimals: 6 },
    Token { chain: 11_155_111, address: h20("1c7D4B196Cb0C7B01d743Fbc6116a902379C7238"), symbol: "USDC", decimals: 6 },
];

/// The listed token at this address. Another address is a contract the device can't vouch for.
pub fn token(chain: u64, at: &Address) -> Option<&'static Token> {
    TOKENS.iter().find(|t| t.chain == chain && t.address == *at)
}
