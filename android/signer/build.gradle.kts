import com.android.build.api.artifact.SingleArtifact

plugins {
    id("com.android.application")
    id("org.jetbrains.kotlin.android")
}

val flatPrototype = providers.gradleProperty("flatPrototype").orNull == "true"
if (flatPrototype) {
    require(listOf("companionPhone", "testerPreview", "upgradeBaseline").none {
        providers.gradleProperty(it).orNull == "true"
    }) { "Flat Lab requires a separate debug installation" }
    layout.buildDirectory.set(layout.projectDirectory.dir("build/flat-lab"))
}

android {
    namespace = "eth.winterlock.admin"
    compileSdk = 35
    ndkVersion = "27.3.13750724"
    buildToolsVersion = "35.0.0"

    buildFeatures { buildConfig = true }

    defaultConfig {
        // Keep existing diagnostic installs separate from the disposable Flat Lab.
        val companion = providers.gradleProperty("companionPhone").orNull == "true"
        // A separate installation for invited testers, outside both release signing histories.
        val preview = providers.gradleProperty("testerPreview").orNull == "true"
        require(!preview || companion) { "A tester preview requires -PcompanionPhone=true" }
        manifestPlaceholders["signerActivity"] = when {
            flatPrototype -> "eth.winterlock.admin.FlatActivity"
            companion -> "eth.winterlock.admin.SignerActivity"
            else -> "eth.winterlock.admin.MainActivity"
        }
        applicationId = when {
            flatPrototype -> "eth.winterlock.admin.flatlab"
            preview -> "eth.winterlock.admin.testnet.preview"
            companion -> "eth.winterlock.admin.testnet"
            else -> "eth.winterlock.admin"
        }
        resValue("string", "app_name", when {
            flatPrototype -> "Winterlock Signer (Flat Lab)"
            preview -> "Winterlock Signer (Preview)"
            companion -> "Winterlock Signer (Testnet)"
            else -> "Winterlock Signer"
        })
        minSdk = 23
        targetSdk = 35
        versionCode = if (flatPrototype) 5 else if (companion) 6 else 4
        versionName = when {
            flatPrototype -> "0.2.0-flat-lab"
            preview -> "0.4.0-preview.1"
            companion -> "0.4.0-testnet.1"
            else -> "0.4.0"
        }
        testInstrumentationRunner = "eth.winterlock.admin.UpgradeCheck"
        ndk { abiFilters += listOf("arm64-v8a", "armeabi-v7a", "x86_64") }
    }

    buildTypes {
        release {
            // JNA and the generated bindings find classes by name: no shrinking
            isMinifyEnabled = false
        }
    }

    compileOptions {
        sourceCompatibility = JavaVersion.VERSION_17
        targetCompatibility = JavaVersion.VERSION_17
    }
    kotlinOptions { jvmTarget = "17" }

    // The Rust side and its Kotlin bindings, built by ../build-rust.sh (task buildRust)
    sourceSets["main"].jniLibs.srcDir(layout.buildDirectory.dir("rust/jniLibs"))
    sourceSets["main"].java.srcDir(layout.buildDirectory.dir("rust/kotlin"))
    if (flatPrototype) {
        sourceSets["main"].java.srcDir("src/flat/java")
        sourceSets["main"].res.srcDir("src/flat/res")
        sourceSets["test"].java.srcDir("src/flatTest/java")
    }

    sourceSets["androidTest"].assets.srcDir("../rust/fixtures")

    // The unit tests call the bindings on this computer's JVM, through its own build of the library
    testOptions.unitTests.all {
        it.systemProperty("jna.library.path", layout.buildDirectory.dir("rust/host").get().asFile.path)
        it.systemProperty("fixtures", rootDir.resolve("rust/fixtures").path)
    }

    // No dependency metadata blob in the APK
    dependenciesInfo {
        includeInApk = false
        includeInBundle = false
    }
}

dependencies {
    implementation("androidx.activity:activity-ktx:1.9.3")
    implementation("androidx.camera:camera-camera2:1.4.1")
    implementation("androidx.camera:camera-lifecycle:1.4.1")
    implementation("androidx.camera:camera-view:1.4.1")
    implementation("com.google.zxing:core:3.5.3")
    implementation("net.java.dev.jna:jna:5.15.0@aar")
    testImplementation("junit:junit:4.13.2")
    // the JVM's JNA (the aar carries Android's native part only)
    testImplementation("net.java.dev.jna:jna:5.15.0")
}

val buildRust by tasks.registering(Exec::class) {
    description = "Builds the Rust side for the phone's ABIs and its Kotlin bindings (android/build-rust.sh)."
    workingDir = rootDir
    commandLine("./build-rust.sh")
    if (flatPrototype) args("--flat-prototype")
    inputs.property("flatPrototype", flatPrototype)
    environment("ANDROID_HOME", android.sdkDirectory.path)
    inputs.files(
        fileTree("../rust") { exclude("target") },
        fileTree("../../core/src"),
        "../../core/Cargo.toml",
        fileTree("../../device/src"),
        "../../device/Cargo.toml",
        fileTree("../../request/src"),
        "../../request/Cargo.toml",
        "../../Cargo.toml",
        "../../Cargo.lock",
        "../release/toolchain.json",
        "../build-rust.sh",
        "../rust/fixtures",
        fileTree("../testtool/parts/src"),
        "../testtool/parts/Cargo.toml",
        "../../contracts/flat-owner.json",
        "../../contracts/flat-tokens.json",
        "../rust/uniffi.toml",
    )
    outputs.dir(layout.buildDirectory.dir("rust"))
}
tasks.named("preBuild") { dependsOn(buildRust) }

/** Fails the build when the merged manifest asks for any permission beyond `allowed`: the app must
 * never get the network, whatever a library's manifest adds. */
abstract class CheckPermissions : DefaultTask() {
    @get:InputFile abstract val manifest: RegularFileProperty
    @get:Input abstract val allowed: ListProperty<String>
    @get:OutputFile abstract val report: RegularFileProperty

    @TaskAction
    fun check() {
        val text = manifest.get().asFile.readText()
        val asked = Regex("""<uses-permission(?:-sdk-23)?\s[^>]*?android:name="([^"]+)"""")
            .findAll(text).map { it.groupValues[1] }.toSortedSet()
        val extra = asked - allowed.get().toSet()
        if (extra.isNotEmpty()) throw GradleException("The merged manifest asks for more than the camera: $extra")
        report.get().asFile.writeText(asked.joinToString("\n", postfix = "\n"))
    }
}

androidComponents {
    if (flatPrototype) beforeVariants { it.enable = it.buildType == "debug" }
    // Exercise package replacement in CI without ever lowering a release version.
    if (providers.gradleProperty("upgradeBaseline").orNull == "true") {
        onVariants(selector().withBuildType("debug")) { variant ->
            variant.outputs.forEach { output ->
                output.versionCode.set(if (providers.gradleProperty("companionPhone").orNull == "true") 5 else 3)
                output.versionName.set("0.3.0-upgrade-fixture")
            }
        }
    }
    onVariants { variant ->
        val name = variant.name.replaceFirstChar { it.uppercase() }
        val check = tasks.register<CheckPermissions>("check${name}Permissions") {
            manifest.set(variant.artifacts.get(SingleArtifact.MERGED_MANIFEST))
            // androidx.core declares a signature permission of the app's own for its receivers
            allowed.set(variant.applicationId.map { listOf("android.permission.CAMERA", "$it.DYNAMIC_RECEIVER_NOT_EXPORTED_PERMISSION") })
            report.set(layout.buildDirectory.file("permissions/${variant.name}.txt"))
        }
        tasks.configureEach { if (this.name == "assemble$name") dependsOn(check) }
    }
}

dependencyLocking { lockAllConfigurations() }

// Host-only fixture for the companion's storage tests. The helper never enters an APK.
val buildFlatD6Fixture by tasks.registering(Exec::class) {
    workingDir = rootDir.parentFile
    commandLine("cargo", "build", "--locked", "--release", "-p", "winterlock-admin-tool", "--example", "flat_d6")
}

tasks.withType<Test>().configureEach {
    dependsOn(buildFlatD6Fixture)
    val target = providers.environmentVariable("CARGO_TARGET_DIR").getOrElse("target")
    val fixture = rootDir.parentFile.resolve(target).resolve("release/examples/flat_d6")
    inputs.file(fixture)
    systemProperty("flatD6Fixture", fixture.absolutePath)
}
