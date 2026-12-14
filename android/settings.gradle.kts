pluginManagement {
    repositories {
        // Resolve the Kotlin Android marker from Maven Central, whose POM we pin.
        // The Plugin Portal publishes different bytes for the same coordinates.
        val kotlinAndroid = "org.jetbrains.kotlin.android"
        google().content { excludeModule(kotlinAndroid, "$kotlinAndroid.gradle.plugin") }
        mavenCentral()
        gradlePluginPortal().content { excludeModule(kotlinAndroid, "$kotlinAndroid.gradle.plugin") }
    }
}
dependencyResolutionManagement {
    repositoriesMode.set(RepositoriesMode.FAIL_ON_PROJECT_REPOS)
    repositories {
        google()
        mavenCentral()
    }
}
rootProject.name = "winterlock-android"
include(":signer")
